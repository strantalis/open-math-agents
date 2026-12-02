import OMAReductions.R_arxiv_1909_07141_R1_H1_R1
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Fin

/-!
# Disproportionate division with concentrated demands
Give an interval to an owner when it satisfies their demand without taking
more than that demand from any other colour. A division of a balanced
subword of the remainder extends over the interval using at most two new
cuts. For three colours, an exact two-colour arc and a second binary division
also settle neighbouring quotas, including unused quota slack, and the case
in which one owner can take a majority half while the others fit in the smaller half.
The equal-quota case on a circle was described by Erel Segal-Halevi (2016),
https://mathoverflow.net/questions/242112 . The cyclic window theorem used here is from
the merged two-colour reduction.
-/
namespace OMA.R_arxiv_1909_07141_R1_H1_R1_H2_R1
open Finset

/-- The concentrated three - colour problem in monotone slot form. -/
def H1 : Prop := ∀ (N L : ℕ) (w : Fin L → Fin 3), 0 < N →
  (∀ i, (univ.filter fun h => w h = i).card = N) → ∀ a : Fin 3 → ℕ,
  (∑ i, a i) ≤ N → (∀ i, 2 ≤ a i) →
  (∀ d (lo hi : Fin L), lo ≤ hi →
    a d ≤ ((Icc lo hi).filter fun x => w x = d).card →
    ∃ i ≠ d, a d < ((Icc lo hi).filter fun x => w x = i).card) →
  (∀ d v, d ≠ v → a d ≤ a v → a d + 1 + (N - ∑ i, a i) < a v) →
  (∀ d, a d ≤ (N + 1) / 2 → N / 2 < ∑ i ∈ univ.erase d, a i) →
  ∃ (r : Fin L → Fin 5) (o : Fin 5 → Fin 3), Monotone r ∧
    ∀ i, a i ≤ (univ.filter fun h => w h = i ∧ o (r h) = i).card

/-- The concentrated higher - colour problem in monotone slot form. -/
def H2 : Prop := ∀ (n : ℕ), 4 ≤ n → ∀ (N L : ℕ) (w : Fin L → Fin n), 0 < N →
  (∀ i, (univ.filter fun h => w h = i).card = N) → ∀ a : Fin n → ℕ,
  (∑ i, a i) ≤ N → (∀ i, 2 ≤ a i) →
  (∀ d (lo hi : Fin L), lo ≤ hi →
    a d ≤ ((Icc lo hi).filter fun x => w x = d).card →
    ∃ i ≠ d, a d < ((Icc lo hi).filter fun x => w x = i).card) →
  ∃ (r : Fin L → Fin (2 * n - 2 + 1)) (o : Fin (2 * n - 2 + 1) → Fin n), Monotone r ∧
    ∀ i, a i ≤ (univ.filter fun h => w h = i ∧ o (r h) = i).card

variable {n L t : ℕ}

/-- Prefix differences count exactly the matching beads in their assigned slots. -/
lemma gain_eq {w : Fin L → Fin n} {q : Fin (t + 1) → Fin (L + 1)}
    {r : Fin L → Fin t} (hs : ∀ j h, h.val < (q j).val ↔ (r h).val < j.val)
    (o : Fin t → Fin n) (i : Fin n) : (∑ j, if o j = i then
      (univ.filter fun h : Fin L => h.val < (q j.succ).val ∧ w h = i).card -
      (univ.filter fun h : Fin L => h.val < (q j.castSucc).val ∧ w h = i).card else 0) = (univ.filter fun h => w h = i ∧ o (r h) = i).card := by
  classical
  let U := univ.filter fun h : Fin L => w h = i ∧ o (r h) = i
  have partition := card_eq_sum_card_fiberwise (f := r) (s := U) (t := univ) (fun x _ => mem_univ _)
  change _ = U.card
  rw [partition]
  apply sum_congr rfl
  intro j _
  let A := univ.filter fun h : Fin L => h.val < (q j.castSucc).val ∧ w h = i
  let B := univ.filter fun h : Fin L => h.val < (q j.succ).val ∧ w h = i
  have sub : A ⊆ B := by
    intro h hh
    obtain ⟨lt,wi⟩ := (mem_filter.mp hh).2
    exact mem_filter.mpr ⟨mem_univ _,(hs _ _).mpr (by have step := (hs _ _).mp lt; exact lt_trans step (Nat.lt_succ_self _)),wi⟩
  by_cases eq : o j = i
  · simp only [eq,if_true]
    change B.card - A.card = _
    rw [← card_sdiff_of_subset sub]
    congr 1
    ext h
    simp only [A,B,U,mem_sdiff,mem_filter,mem_univ,true_and,hs,Fin.val_succ,Fin.val_castSucc]
    constructor
    · rintro ⟨⟨hh,wi⟩,neg⟩
      have er : r h = j := Fin.ext (by omega)
      exact ⟨⟨wi,er ▸ eq⟩,er⟩
    · rintro ⟨⟨wi,_⟩,er⟩
      rw [er]; simp [wi]
  · simp only [eq,if_false]
    symm
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro h mem
    obtain ⟨hu,er⟩ := mem_filter.mp mem
    exact eq (er ▸ (mem_filter.mp hu).2.2)

/-- Locate each bead in the interval of a monotone list of cuts. -/
lemma locate {q : Fin (t + 1) → Fin (L + 1)} (mon : Monotone q) (zero : q 0 = 0)
    (last : q (Fin.last t) = Fin.last L) :
    ∃ r : Fin L → Fin t, Monotone r ∧ ∀ j h, h.val < (q j).val ↔ (r h).val < j.val := by
  let S (h : Fin L) := univ.filter fun j : Fin (t + 1) => (q j).val ≤ h.val
  have ne (h : Fin L) : (S h).Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_univ _, by rw [zero]; exact Nat.zero_le _⟩⟩
  let u (h : Fin L) := (S h).max' (ne h)
  have member (h : Fin L) : (q (u h)).val ≤ h.val := by
    have hu : u h ∈ S h := max'_mem _ _
    exact (mem_filter.mp hu).2
  have bound (h : Fin L) : (u h).val < t := by
    by_contra! le
    have eu : u h = Fin.last t := Fin.ext (by simp; have := (u h).isLt; omega)
    have bad := member h
    rw [eu,last] at bad
    exact (Nat.not_le_of_lt h.isLt) bad
  let r (h : Fin L) : Fin t := ⟨(u h).val,bound h⟩
  refine ⟨r,?_,?_⟩
  · intro x y le
    exact le_max' (S y) (u x) (mem_filter.mpr ⟨mem_univ _,(member x).trans le⟩)
  · intro j h
    change _ ↔ (u h).val < j.val
    constructor
    · intro lt
      by_contra! bad
      exact (Nat.not_le_of_lt lt) (Nat.le_trans (mon (show j ≤ u h from bad)) (member h))
    · intro lt
      by_contra! bad
      have le := le_max' (S h) j (mem_filter.mpr ⟨mem_univ _,bad⟩)
      exact (not_le_of_gt lt) le

/-- Turn monotone slot assignments into cuts at integer bead boundaries. -/
lemma realize (r : Fin L → Fin t) (hr : Monotone r) :
    ∃ q : Fin (t + 1) → Fin (L + 1), Monotone q ∧ q 0 = 0 ∧ q (Fin.last t) = Fin.last L ∧
      ∀ j h, h.val < (q j).val ↔ (r h).val < j.val := by
  let q (j : Fin (t + 1)) : Fin (L + 1) :=
    ⟨(univ.filter fun h => (r h).val < j.val).card, by
      have := card_le_univ (univ.filter fun h : Fin L => (r h).val < j.val)
      simpa using Nat.lt_succ_of_le this⟩
  have spec (j : Fin (t + 1)) (h : Fin L) : h.val < (q j).val ↔ (r h).val < j.val := by
    change h.val < (univ.filter fun x : Fin L => (r x).val < j.val).card ↔ _
    constructor
    · intro lt
      by_contra! bad
      have sub : (univ.filter fun x : Fin L => (r x).val < j.val) ⊆ Iio h := by
        intro x hx
        apply mem_Iio.mpr
        by_contra! le
        have := hr le
        have hh := (mem_filter.mp hx).2
        omega
      have := card_le_card sub
      rw [Fin.card_Iio] at this; omega
    · intro lt
      have sub : Iic h ⊆ (univ.filter fun x : Fin L => (r x).val < j.val) := by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (hr (mem_Iic.mp hx)) lt⟩
      have := card_le_card sub
      rw [Fin.card_Iic] at this; omega
  have valid : Monotone q ∧ q 0 = 0 ∧ q (Fin.last t) = Fin.last L := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      change (univ.filter fun h : Fin L => (r h).val < a.val).card ≤ (univ.filter fun h : Fin L => (r h).val < b.val).card
      exact card_le_card (monotone_filter_right univ fun _ _ ha => Nat.lt_of_lt_of_le ha hab)
    · apply Fin.ext; simp [q]
    · apply Fin.ext; simp [q]
  exact ⟨q,valid.1,valid.2.1,valid.2.2,spec⟩

/-- Give the chosen interval to d and retain a balanced subword of N−a(d)
beads of each other colour. Reinsertion adds at most two cuts. -/
lemma lift_interval {N : ℕ} (hn : 3 ≤ n) (w : Fin L → Fin n) (a : Fin n → ℕ)
    (bal : ∀ i, (univ.filter fun h => w h = i).card = N) (budget : (∑ i, a i) ≤ N)
    (d : Fin n) (lo hi : Fin L)
    (take : a d ≤ ((Icc lo hi).filter fun x => w x = d).card)
    (spare : ∀ i ≠ d, ((Icc lo hi).filter fun x => w x = i).card ≤ a d)
    (core : ∀ (M m : ℕ) (c : Fin m → Fin (n - 1)), 0 < M → (∀ i, (univ.filter fun h => c h = i).card = M) →
      ∀ b : Fin (n - 1) → ℕ, (∑ i,b i) ≤ M →
      ∃ (r : Fin m → Fin (2 * (n - 1) - 2 + 1)) (o : Fin (2 * (n - 1) - 2 + 1) → Fin (n - 1)), Monotone r ∧
        ∀ i, b i ≤ (univ.filter fun h => c h = i ∧ o (r h) = i).card) :
    ∃ (r : Fin L → Fin (2 * n - 2 + 1)) (o : Fin (2 * n - 2 + 1) → Fin n), Monotone r ∧
      ∀ i, a i ≤ (univ.filter fun h => w h = i ∧ o (r h) = i).card := by
  classical
  let colours := univ.erase d
  have size : colours.card = n - 1 := by simp [colours,card_erase_of_mem]
  let E := colours.orderIsoOfFin size
  let e : Fin (n - 1) ↪ Fin n := E.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have image : univ.map e = colours := by
    ext i; constructor
    · intro h; obtain ⟨j,_, rfl⟩ := mem_map.mp h; exact (E j).prop
    · intro h
      let j : colours := ⟨i,h⟩
      exact mem_map.mpr ⟨E.symm j,mem_univ _,congrArg Subtype.val (E.apply_symm_apply j)⟩
  have sumrest : (∑ i : Fin (n - 1),a (e i)) + a d = ∑ i, a i := by
    rw [←show (∑ i ∈ univ.map e,a i) = ∑ i,a (e i) by simp, image]
    exact sum_erase_add univ a (mem_univ d)
  let M := N - a d
  have budget2 : (∑ i,a (e i)) ≤ M := by dsimp [M]; omega
  by_cases empty : M = 0
  · have only (i : Fin n) (ne : i ≠ d) : a i = 0 := by
      let k : Fin (n - 1) := E.symm ⟨i,mem_erase.mpr ⟨ne,mem_univ _⟩⟩
      have ek : e k = i := congrArg Subtype.val (E.apply_symm_apply _)
      have le := single_le_sum (f := fun j => a (e j)) (fun _ _ => Nat.zero_le _) (mem_univ k)
      rw [ek] at le; omega
    refine ⟨fun _ => 0, fun _ => d,monotone_const, fun i => ?_⟩
    by_cases eq : i = d
    · subst i; simp [bal]; omega
    · simp [only i eq]
  have positive : 0 < M := Nat.pos_of_ne_zero empty
  let B := Icc lo hi
  have pick (k : Fin (n - 1)) :
      ∃ T ⊆ (univ.filter (fun x => w x = e k)) \ B, T.card = M := by
    apply exists_subset_card_eq
    let A := univ.filter fun x => w x = e k
    let U := B.filter fun x => w x = e k
    have sub : U ⊆ A := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    have eq : A \ B = A \ U := by ext x; simp [A,U]; tauto
    change M ≤ (A \ B).card
    rw [eq,card_sdiff_of_subset sub]
    have ne : e k ≠ d := (mem_erase.mp (E k).prop).1
    have full : A.card = N := bal _
    have cap : U.card ≤ a d := spare _ ne
    dsimp only [M]; omega
  choose T subset sizeT using pick
  have tagged {k x} (hx : x ∈ T k) : w x = e k ∧ x∉B := by
    have h := mem_sdiff.mp (subset k hx)
    exact ⟨(mem_filter.mp h.1).2,h.2⟩
  let X := univ.biUnion T
  let P := X.orderIsoOfFin rfl
  let f (j : Fin X.card) := (P j).val
  have fi : Function.Injective f := fun x y eq => P.injective (Subtype.ext eq)
  have fm : Monotone f := fun _ _ le => P.monotone le
  have colourOf (j : Fin X.card) : ∃ k, f j ∈ T k := by
    obtain ⟨k,_,h⟩ := mem_biUnion.mp (P j).prop
    exact ⟨k,h⟩
  choose c member using colourOf
  have hc (j : Fin X.card) := (tagged (member j)).1
  have bal2 (k : Fin (n - 1)) : (univ.filter fun j => c j = k).card = M := by
    rw [←sizeT k,←card_image_of_injective _ fi]
    congr 1; ext x
    simp only [mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,hj, rfl⟩; exact hj ▸ member j
    · intro hx
      let v : X := ⟨x,mem_biUnion.mpr ⟨k,mem_univ _,hx⟩⟩
      have fx : f (P.symm v) = x := congrArg Subtype.val (P.apply_symm_apply v)
      exact ⟨_,e.injective ((hc _).symm.trans ((congrArg w fx).trans (tagged hx).1)),fx⟩
  obtain ⟨r,o,mr,quota⟩ := core M _ c positive bal2 (a ∘ e) budget2
  let I (x : Fin L) := univ.filter fun j => f j ≤ x
  let extR (x : Fin L) := (I x).sup r
  have mext : Monotone extR := fun _ _ le => sup_mono (monotone_filter_right _ fun _ _ h => h.trans le)
  have agree (j : Fin X.card) : extR (f j) = r j := by
    apply le_antisymm
    · apply Finset.sup_le; intro i hi
      apply mr
      exact (fm.strictMono_of_injective fi).le_iff_le.mp (mem_filter.mp hi).2
    · exact le_sup (f := r) (mem_filter.mpr ⟨mem_univ _,le_rfl⟩)
  let shift (x : Fin L) : ℕ := if x < lo then 0 else if x ≤ hi then 1 else 2
  have msh : Monotone shift := by
    intro x y le; dsimp [shift]; split_ifs <;> omega
  let v (x : Fin L) : Fin (2 * n - 2 + 1) := ⟨(extR x).val + shift x, by
    have lt := (extR x).isLt; dsimp [shift]; split_ifs <;> omega⟩
  have mv : Monotone v := fun _ _ le => Nat.add_le_add (mext le) (msh le)
  have one (x : Fin L) : shift x = 1 ↔ x ∈ B := by
    rw [show x ∈ B ↔ lo ≤ x ∧ x ≤ hi from mem_Icc]
    by_cases left : x < lo
    · simp [shift,left,not_le.mpr left]
    · by_cases right : x ≤ hi <;> simp [shift,left,right,le_of_not_gt left]
  let label (x : Fin L) := if x ∈ B then d else e (o (extR x))
  have consistent (x y : Fin L) (eq : v x = v y) : label x = label y := by
    wlog le : x ≤ y generalizing x y
    · exact (this y x eq.symm (le_of_not_ge le)).symm
    have same := congrArg Fin.val eq
    change (extR x).val + shift x = (extR y).val + shift y at same
    have h₁ : (extR x).val ≤ (extR y).val := mext le
    have h₂ := msh le
    have er : extR x = extR y := Fin.ext (by omega)
    have hs : shift x = shift y := by omega
    have ez : x ∈ B ↔ y ∈ B := by rw [←one,←one,hs]
    simp only [label,er,ez]
  let owners (j : Fin (2 * n - 2 + 1)) := if ex : ∃ x,v x = j then label ex.choose else d
  have chosen (x : Fin L) : owners (v x) = label x := by
    have ex : ∃ y,v y = v x := ⟨x, rfl⟩
    exact (dif_pos ex).trans (consistent _ _ ex.choose_spec)
  refine ⟨v,owners,mv, fun i => ?_⟩
  by_cases eq : i = d
  · subst i
    apply take.trans (card_le_card ?_)
    intro x hx
    obtain ⟨inside,wx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,wx, by simp [chosen,label,show x ∈ B from inside]⟩
  let k : Fin (n - 1) := E.symm ⟨i,mem_erase.mpr ⟨eq,mem_univ _⟩⟩
  have ek : e k = i := congrArg Subtype.val (E.apply_symm_apply _)
  have h := quota k
  change a (e k) ≤ _ at h
  rw [ek,←card_image_of_injective _ fi] at h
  apply h.trans (card_le_card ?_)
  intro x hx
  obtain ⟨j,hj, rfl⟩ := mem_image.mp hx
  obtain ⟨cj,oj⟩ := (mem_filter.mp hj).2
  have colour : w (f j) = i := (hc j).trans ((congrArg e cj).trans ek)
  have nz : f j∉B := (tagged (member j)).2
  exact mem_filter.mpr ⟨mem_univ _,colour, by simp [chosen,label,nz,agree,oj,ek]⟩

/-- Exact counts in the two-colour splitting construction. This strengthens the quota conclusion of the merged two-colour proof, using its cyclic window and the same cut witnesses. -/
theorem exact_binary :
    ∀ (N L : ℕ) (w : Fin L → Fin 2), 0 < N →
      let cnt (i : Fin 2) (j : Fin (L + 1)) :=
        (Finset.univ.filter fun h : Fin L => h.val < j.val ∧ w h = i).card
      (∀ i, cnt i (Fin.last L) = N) →
      ∀ (a : Fin 2 → ℕ), ∑ i, a i = N →
        ∃ (q : Fin 4 → Fin (L + 1)) (o : Fin 3 → Fin 2),
          Monotone q ∧ q 0 = 0 ∧ q (Fin.last 3) = Fin.last L ∧
          ∀ i, a i = ∑ j, if o j = i then
            cnt i (q j.succ) - cnt i (q j.castSucc) else 0 := by
  intro N L w hN cnt hbal a hsum
  have ha01 : a 0 + a 1 = N := by simpa [Fin.sum_univ_two] using hsum
  let c0 : ℕ → ℕ := fun m => (Finset.univ.filter fun h : Fin L => h.val < m ∧ w h = 0).card
  let c1 : ℕ → ℕ := fun m => (Finset.univ.filter fun h : Fin L => h.val < m ∧ w h = 1).card
  have hc0_zero : c0 0 = 0 := by simp [c0]
  have hc1_zero : c1 0 = 0 := by simp [c1]
  have hc0_L : c0 L = N := by simpa [c0, cnt] using hbal 0
  have hc1_L : c1 L = N := by simpa [c1, cnt] using hbal 1
  have hL : L = 2 * N := by
    have h := OMA.R_arxiv_1909_07141_R1_H1_R1.prefix_sum_two w L le_rfl
    change c0 L + c1 L = L at h
    omega
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by
    intro ⟨v, hv⟩
    have hv01 : v = 0 ∨ v = 1 := by omega
    rcases hv01 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_cases ha0_zero : a 0 = 0
  · let q : Fin 4 → Fin (L + 1) := ![0, 0, 0, Fin.last L]
    let o : Fin 3 → Fin 2 := ![1, 1, 1]
    refine ⟨q, o, ?_, rfl, rfl, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [q, Fin.le_iff_val_le_val]
    · intro i
      rcases hfin2 i with rfl | rfl
      · simp [ha0_zero,Fin.sum_univ_three,o]
      · have hsum3 : (∑ j : Fin 3, if o j = 1 then cnt 1 (q j.succ) - cnt 1 (q j.castSucc) else 0) =
            (cnt 1 0 - cnt 1 0) + (cnt 1 0 - cnt 1 0) + (cnt 1 (Fin.last L) - cnt 1 0) := by
          rw [Fin.sum_univ_three]
          rfl
        rw [hsum3, hbal 1]
        have hcnt0 : cnt 1 0 = 0 := by simp [cnt]
        rw [hcnt0]
        omega
  · by_cases ha0_ge : N ≤ a 0
    · have ha0_eq : a 0 = N := by omega
      have ha1_zero : a 1 = 0 := by omega
      let q : Fin 4 → Fin (L + 1) := ![0, 0, 0, Fin.last L]
      let o : Fin 3 → Fin 2 := ![0, 0, 0]
      refine ⟨q, o, ?_, rfl, rfl, ?_⟩
      · intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all [q, Fin.le_iff_val_le_val]
      · intro i
        rcases hfin2 i with rfl | rfl
        · have hsum3 : (∑ j : Fin 3, if o j = 0 then cnt 0 (q j.succ) - cnt 0 (q j.castSucc) else 0) =
              (cnt 0 0 - cnt 0 0) + (cnt 0 0 - cnt 0 0) + (cnt 0 (Fin.last L) - cnt 0 0) := by
            rw [Fin.sum_univ_three]
            rfl
          rw [hsum3, hbal 0]
          have hcnt0 : cnt 0 0 = 0 := by simp [cnt]
          rw [hcnt0]
          omega
        · simp [ha1_zero,Fin.sum_univ_three,o]
    · have ha0_pos : 0 < a 0 := Nat.pos_of_ne_zero ha0_zero
      have ha0_lt : a 0 < N := Nat.lt_of_not_ge ha0_ge
      have hstep0 : ∀ m < L, c0 (m + 1) = c0 m ∨ c0 (m + 1) = c0 m + 1 := by
        intro m hm
        rcases OMA.R_arxiv_1909_07141_R1_H1_R1.prefix_step_two w m hm with ⟨h0, _⟩ | ⟨h0, _⟩
        · exact Or.inr h0
        · exact Or.inl h0
      obtain ⟨s, hs_lt, hhit⟩ := OMA.R_arxiv_1909_07141_R1_H1_R1.exists_cyclic_hit c0 hc0_zero hc0_L hL ha0_pos ha0_lt hstep0
      by_cases hsK : s + 2 * a 0 ≤ L
      · rw [if_pos hsK] at hhit
        let q0 : Fin (L + 1) := 0
        let q1 : Fin (L + 1) := ⟨s, by omega⟩
        let q2 : Fin (L + 1) := ⟨s + 2 * a 0, by omega⟩
        let q3 : Fin (L + 1) := Fin.last L
        let q : Fin 4 → Fin (L + 1) := ![q0, q1, q2, q3]
        let o : Fin 3 → Fin 2 := ![1, 0, 1]
        refine ⟨q, o, ?_, rfl, rfl, ?_⟩
        · intro x y hxy
          fin_cases x <;> fin_cases y <;> (simp_all [q, q0, q1, q2, q3, Fin.le_iff_val_le_val] <;> omega)
        · have hm01_s := OMA.R_arxiv_1909_07141_R1_H1_R1.prefix_sum_two w s (by omega)
          have hm01_sK := OMA.R_arxiv_1909_07141_R1_H1_R1.prefix_sum_two w (s + 2 * a 0) hsK
          change c0 s + c1 s = s at hm01_s
          change c0 (s + 2 * a 0) + c1 (s + 2 * a 0) = s + 2 * a 0 at hm01_sK
          have hmono0 : c0 s ≤ c0 (s + 2 * a 0) := OMA.R_arxiv_1909_07141_R1_H1_R1.prefix_mono_nat w 0 (by omega)
          have hmono1_a : c1 s ≤ c1 (s + 2 * a 0) := OMA.R_arxiv_1909_07141_R1_H1_R1.prefix_mono_nat w 1 (by omega)
          have hmono1_b : c1 (s + 2 * a 0) ≤ c1 L := OMA.R_arxiv_1909_07141_R1_H1_R1.prefix_mono_nat w 1 hsK
          intro i
          rcases hfin2 i with rfl | rfl
          · have hsum3 : (∑ j : Fin 3, if o j = 0 then cnt 0 (q j.succ) - cnt 0 (q j.castSucc) else 0) =
                0 + (c0 (s + 2 * a 0) - c0 s) + 0 := by
              rw [Fin.sum_univ_three]
              rfl
            rw [hsum3]
            omega
          · have hsum3 : (∑ j : Fin 3, if o j = 1 then cnt 1 (q j.succ) - cnt 1 (q j.castSucc) else 0) =
                (c1 s - c1 0) + 0 + (c1 L - c1 (s + 2 * a 0)) := by
              rw [Fin.sum_univ_three]
              rfl
            rw [hsum3]
            omega
      · rw [if_neg hsK] at hhit
        let t := s + 2 * a 0 - L
        have ht_le_s : t ≤ s := by dsimp [t]; omega
        have hs_le_L : s ≤ L := Nat.le_of_lt hs_lt
        let q0 : Fin (L + 1) := 0
        let q1 : Fin (L + 1) := ⟨t, by omega⟩
        let q2 : Fin (L + 1) := ⟨s, by omega⟩
        let q3 : Fin (L + 1) := Fin.last L
        let q : Fin 4 → Fin (L + 1) := ![q0, q1, q2, q3]
        let o : Fin 3 → Fin 2 := ![0, 1, 0]
        refine ⟨q, o, ?_, rfl, rfl, ?_⟩
        · intro x y hxy
          fin_cases x <;> fin_cases y <;> (simp_all [q, q0, q1, q2, q3, Fin.le_iff_val_le_val] <;> omega)
        · have hm01_t := OMA.R_arxiv_1909_07141_R1_H1_R1.prefix_sum_two w t (by omega)
          have hm01_s := OMA.R_arxiv_1909_07141_R1_H1_R1.prefix_sum_two w s hs_le_L
          change c0 t + c1 t = t at hm01_t
          change c0 s + c1 s = s at hm01_s
          have hhit_t : (c0 t : ℤ) + (N : ℤ) - (c0 s : ℤ) = (a 0 : ℤ) := hhit
          have hmono0_a : c0 t ≤ c0 s := OMA.R_arxiv_1909_07141_R1_H1_R1.prefix_mono_nat w 0 ht_le_s
          have hmono0_b : c0 s ≤ c0 L := OMA.R_arxiv_1909_07141_R1_H1_R1.prefix_mono_nat w 0 hs_le_L
          have hmono1_a : c1 t ≤ c1 s := OMA.R_arxiv_1909_07141_R1_H1_R1.prefix_mono_nat w 1 ht_le_s
          have ht_def : t + L = s + 2 * a 0 := by dsimp [t]; omega
          intro i
          rcases hfin2 i with rfl | rfl
          · have hsum3 : (∑ j : Fin 3, if o j = 0 then cnt 0 (q j.succ) - cnt 0 (q j.castSucc) else 0) =
                (c0 t - c0 0) + 0 + (c0 L - c0 s) := by
              rw [Fin.sum_univ_three]
              rfl
            rw [hsum3]
            omega
          · have hsum3 : (∑ j : Fin 3, if o j = 1 then cnt 1 (q j.succ) - cnt 1 (q j.castSucc) else 0) =
                0 + (c1 s - c1 t) + 0 := by
              rw [Fin.sum_univ_three]
              rfl
            rw [hsum3]
            omega

/-- Project two disjoint sets into a two-colour word. A three-slot labelling on this
word lifts over all omitted positions with the same counts for both colours. -/
theorem project_two {L : ℕ} (X Y : Finset (Fin L)) (disj : Disjoint X Y) :
    ∃ (m : ℕ) (c : Fin m → Fin 2),
      (univ.filter fun j => c j=0).card=X.card ∧
      (univ.filter fun j => c j=1).card=Y.card ∧
      ∀ (r : Fin m → Fin 3) (o : Fin 3 → Fin 2), Monotone r →
      ∃ R : ((Fin L →o Fin 3) × (Fin 3 → Bool)),
        (univ.filter fun j => c j=0 ∧ o (r j)=0).card=(X.filter fun x => R.2 (R.1 x)=true).card ∧
        (univ.filter fun j => c j=1 ∧ o (r j)=1).card=(Y.filter fun x => R.2 (R.1 x)=false).card := by
  classical
  let V := X ∪ Y
  let P := V.orderIsoOfFin rfl
  let f (j : Fin V.card) := (P j).val
  have fi : Function.Injective f := fun x y eq => P.injective (Subtype.ext eq)
  have inc : StrictMono f := fun _ _ h => P.strictMono h
  let c (j : Fin V.card) : Fin 2 := if f j∈X then 0 else 1
  have zero (j) : c j=0 ↔ f j∈X := by simp [c]
  have one (j) : c j=1 ↔ f j∈Y := by
    by_cases h : f j∈X
    · have hy : f j∉Y := fun a => Finset.disjoint_left.mp disj h a
      simp [c,h,hy]
    · have hy : f j∈Y := (mem_union.mp (P j).prop).resolve_left h
      simp [c,h,hy]
  have fiber (i : Fin 2) (S : Finset (Fin L)) (sub : S⊆V) (mem : ∀ j,c j=i ↔ f j∈S)
      (Q : Fin L → Prop) [DecidablePred Q] :
      (univ.filter fun j => c j=i ∧ Q (f j)).card=(S.filter Q).card := by
    rw [←card_image_of_injective _ fi]
    congr 1; ext x
    simp only [mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,⟨col,h⟩,rfl⟩; exact ⟨(mem j).mp col,h⟩
    · rintro ⟨hx,hq⟩
      let b : V := ⟨x,sub hx⟩
      have e : f (P.symm b)=x := congrArg Subtype.val (P.apply_symm_apply _)
      exact ⟨_,⟨(mem _).mpr (e ▸ hx),e ▸ hq⟩,e⟩
  refine ⟨V.card,c,?_,?_,?_⟩
  · simpa using fiber 0 X subset_union_left zero (fun _ => True)
  · simpa using fiber 1 Y subset_union_right one (fun _ => True)
  intro r o mr
  let extR (x : Fin L) := (univ.filter fun j => f j≤x).sup r
  have mon : Monotone extR := fun _ _ h => sup_mono (monotone_filter_right _ fun _ _ h' => h'.trans h)
  have agree (j : Fin V.card) : extR (f j)=r j := by
    apply le_antisymm
    · apply Finset.sup_le; intro i hi; exact mr (inc.le_iff_le.mp (mem_filter.mp hi).2)
    · exact le_sup (f := r) (mem_filter.mpr ⟨mem_univ _,le_rfl⟩)
  let R : ((Fin L →o Fin 3) × (Fin 3 → Bool)) := ⟨⟨extR,mon⟩,fun j => decide (o j=0)⟩
  have keep (j) : R.2 (R.1 (f j)) ↔ o (r j)=0 := by simp [R,agree]
  have outside (j) : (R.2 (R.1 (f j)))=false ↔ o (r j)=1 := by
    change decide (o (extR (f j))=0)=false ↔ _
    rw [agree]
    generalize o (r j)=i
    fin_cases i <;> decide
  refine ⟨R,?_,?_⟩
  · simpa only [keep] using fiber 0 X subset_union_left zero (fun x => R.2 (R.1 x)=true)
  · simpa only [outside] using fiber 1 Y subset_union_right one (fun x => R.2 (R.1 x)=false)


/-- Mark exactly k of each of two disjoint, equally large sets of beads with two cuts.
Beads outside these sets can occur anywhere in the strand. -/
theorem binary_region {L N k : ℕ} (X Y : Finset (Fin L)) (disj : Disjoint X Y)
    (nx : X.card=N) (ny : Y.card=N) (hk : k≤N) :
    ∃ R : ((Fin L →o Fin 3) × (Fin 3 → Bool)), (X.filter fun x => R.2 (R.1 x)).card=k ∧
      (Y.filter fun x => R.2 (R.1 x)).card=k := by
  classical
  by_cases empty : N=0
  · have hz : k=0 := by omega
    exact ⟨⟨⟨fun _ => 0,monotone_const⟩,fun _ => false⟩,by simp [hz],by simp [hz]⟩
  obtain ⟨m,c,c0,c1,lift⟩ := project_two X Y disj
  have bal (i : Fin 2) : (univ.filter fun h : Fin m => h.val < (Fin.last m).val ∧ c h=i).card=N := by
    fin_cases i
    · simpa using c0.trans nx
    · simpa using c1.trans ny
  let a : Fin 2 → ℕ := ![k,N-k]
  have budget : (∑ i,a i)=N := by simp [a,Fin.sum_univ_two]; omega
  obtain ⟨q,o,mq,z,last,quota⟩ := exact_binary N _ c (Nat.pos_of_ne_zero empty) bal a budget
  obtain ⟨r,mr,spec⟩ := locate mq z last
  obtain ⟨R,xeq,yeq⟩ := lift r o mr
  have first := (quota 0).trans (gain_eq spec o 0)
  have second := (quota 1).trans (gain_eq spec o 1)
  have part : (Y.filter (fun x => R.2 (R.1 x)=true)).card + (Y.filter (fun x => R.2 (R.1 x)=false)).card=Y.card := by
    simpa using card_filter_add_card_filter_not (s := Y) (p := fun x => R.2 (R.1 x)=true)
  refine ⟨R,(first.trans xeq).symm,?_⟩
  change N-k=_ at second
  rw [←second.trans yeq,ny] at part
  omega

/-- Overlay two binary regions by ordering their combined boundary events. -/
theorem overlay {L n : ℕ} [NeZero n] (R S : ((Fin L →o Fin 3) × (Fin 3 → Bool))) (label : Bool → Bool → Fin n) :
    ∃ (r : Fin L → Fin 5) (o : Fin 5 → Fin n), Monotone r ∧
      ∀ x,o (r x)=label (R.2 (R.1 x)) (S.2 (S.1 x)) := by
  classical
  let r (x : Fin L) : Fin 5 := ⟨(R.1 x).val+(S.1 x).val,by have := (R.1 x).isLt; have := (S.1 x).isLt; omega⟩
  have mono : Monotone r := fun _ _ le => Nat.add_le_add (R.1.monotone le) (S.1.monotone le)
  have same (x y : Fin L) (h : r x=r y) : R.1 x=R.1 y ∧ S.1 x=S.1 y := by
    wlog le : x≤y generalizing x y
    · obtain ⟨a,b⟩ := this y x h.symm (le_of_not_ge le)
      exact ⟨a.symm,b.symm⟩
    have h1 : (R.1 x).val ≤ (R.1 y).val := R.1.monotone le
    have h2 : (S.1 x).val ≤ (S.1 y).val := S.1.monotone le
    have h3 := congrArg Fin.val h
    change (R.1 x).val+(S.1 x).val=(R.1 y).val+(S.1 y).val at h3
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  let o (j : Fin 5) := if h : ∃ x,r x=j then label (R.2 (R.1 h.choose)) (S.2 (S.1 h.choose)) else 0
  refine ⟨r,o,mono,fun x => ?_⟩
  have h : ∃ y,r y=r x := ⟨x,rfl⟩
  obtain ⟨a,b⟩ := same _ _ h.choose_spec
  simp [o,h,a,b]

theorem complement_card {L : ℕ} (T : Finset (Fin L)) (R : ((Fin L →o Fin 3) × (Fin 3 → Bool))) :
    (T.filter fun x => R.2 (R.1 x)=false).card + (T.filter fun x => R.2 (R.1 x)=true).card=T.card := by
  simpa using card_filter_add_card_filter_not (s := T) (p := fun x => R.2 (R.1 x)=false)

/-- The remaining two owners may draw upon any M beads of their colours outside the
first region. The two regional divisions together have at most four cuts. -/
theorem divide_remainder {L M : ℕ} (w : Fin L → Fin 3) (a : Fin 3 → ℕ) (d v z : Fin 3)
    (covers : ∀ i : Fin 3,i=d ∨ i=v ∨ i=z) (distinct : v≠z)
    (R : ((Fin L →o Fin 3) × (Fin 3 → Bool))) (take : a d ≤ (((univ.filter fun x => w x=d)).filter fun x => R.2 (R.1 x)=true).card)
    (left : M ≤ (((univ.filter fun x => w x=v)).filter fun x => R.2 (R.1 x)=false).card)
    (right : M ≤ (((univ.filter fun x => w x=z)).filter fun x => R.2 (R.1 x)=false).card)
    (budget : a v+a z≤M) : ∃ (r : Fin L → Fin 5) (o : Fin 5 → Fin 3), Monotone r ∧
      ∀ i, a i ≤ (univ.filter fun x => w x=i ∧ o (r x)=i).card := by
  classical
  obtain ⟨X,xsub,nx⟩ := exists_subset_card_eq left
  obtain ⟨Y,ysub,ny⟩ := exists_subset_card_eq right
  have disj : Disjoint X Y := by
    apply disjoint_left.mpr; intro x hx hy
    have vcol := (mem_filter.mp (mem_filter.mp (xsub hx)).1).2
    have zcol := (mem_filter.mp (mem_filter.mp (ysub hy)).1).2
    exact distinct (vcol.symm.trans zcol)
  obtain ⟨S,xx,yy⟩ := binary_region (k := a v) X Y disj nx ny (by omega)
  obtain ⟨r,o,mr,rule⟩ := overlay R S (fun inside first => if inside then d else if first then v else z)
  refine ⟨r,o,mr,fun i => ?_⟩
  rcases covers i with rfl|rfl|rfl
  · apply take.trans (card_le_card ?_)
    intro x hx
    obtain ⟨col,inside⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp col).2,by simp [rule,inside]⟩
  · rw [←xx]; apply card_le_card; intro x hx
    obtain ⟨mem,inside⟩ := mem_filter.mp hx
    obtain ⟨col,out⟩ := mem_filter.mp (xsub mem)
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp col).2,by simp [rule,out,inside]⟩
  · have ymax := complement_card Y S
    rw [yy,ny] at ymax
    apply (show a i≤(Y.filter fun x => S.2 (S.1 x)=false).card by omega).trans (card_le_card ?_)
    intro x hx
    obtain ⟨mem,out2⟩ := mem_filter.mp hx
    obtain ⟨col,out⟩ := mem_filter.mp (ysub mem)
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp col).2,by simp [rule,out,out2]⟩

/-- If a pair of quotas can be padded to k and k+1 within the total budget (or both to
k), then no arrangement of the three colours requires five cuts. -/
theorem close_pair {L N k : ℕ} (w : Fin L → Fin 3) (a : Fin 3 → ℕ)
    (d v z : Fin 3) (dz : d≠z) (vz : v≠z)
    (cover : ∀ i : Fin 3,i=d ∨ i=v ∨ i=z)
    (bal : ∀ i,((univ.filter fun x => w x=i)).card=N)
    (small : a d≤k) (next : a v≤k+1) (order : a d≤a v) (total : k+a v+a z≤N) :
    ∃ (r : Fin L → Fin 5) (o : Fin 5 → Fin 3), Monotone r ∧
      ∀ i, a i ≤ (univ.filter fun x => w x=i ∧ o (r x)=i).card := by
  classical
  have disj : Disjoint ((univ.filter fun x => w x=d)) ((univ.filter fun x => w x=z)) := by
    apply disjoint_left.mpr; intro x hx hy
    exact dz ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  obtain ⟨R,dd,zz⟩ := binary_region (k := k) _ _ disj (bal d) (bal z) (by omega)
  have remd := complement_card ((univ.filter fun x => w x=d)) R
  have remv := complement_card ((univ.filter fun x => w x=v)) R
  have remz := complement_card ((univ.filter fun x => w x=z)) R
  rw [dd,bal] at remd
  rw [bal] at remv
  rw [zz,bal] at remz
  by_cases enough : a v≤(((univ.filter fun x => w x=v)).filter fun x => R.2 (R.1 x)=true).card
  · exact divide_remainder (M := N-k) w a v d z
      (fun i => (cover i).elim (fun h => Or.inr (Or.inl h))
        (fun h => h.elim Or.inl (fun e => Or.inr (Or.inr e)))) dz R enough
      (by omega) (by omega) (by omega)
  · exact divide_remainder (M := N-k) w a d v z cover vz R (by omega)
      (by omega) (by omega) (by omega)

/-- If one designated owner can take a majority half while the other two quotas fit
within the smaller half, four cuts suffice, independently of the three weights. -/
theorem half_pair {L N : ℕ} (w : Fin L → Fin 3) (a : Fin 3 → ℕ) (d v z : Fin 3)
    (vz : v≠z) (cover : ∀ i : Fin 3,i=d ∨ i=v ∨ i=z)
    (bal : ∀ i,((univ.filter fun x => w x=i)).card=N) (big : a d≤(N+1)/2) (both : a v+a z≤N/2) :
    ∃ (r : Fin L → Fin 5) (o : Fin 5 → Fin 3), Monotone r ∧
      ∀ i, a i ≤ (univ.filter fun x => w x=i ∧ o (r x)=i).card := by
  classical
  have disj : Disjoint ((univ.filter fun x => w x=v)) ((univ.filter fun x => w x=z)) := by
    apply disjoint_left.mpr; intro x hx hy
    exact vz ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  obtain ⟨R,vv,zz⟩ := binary_region (k := N/2) _ _ disj (bal v) (bal z) (by omega)
  have dd := complement_card ((univ.filter fun x => w x=d)) R
  have remv := complement_card ((univ.filter fun x => w x=v)) R
  have remz := complement_card ((univ.filter fun x => w x=z)) R
  rw [bal] at dd; rw [vv,bal] at remv; rw [zz,bal] at remz
  by_cases wins : a d ≤ (((univ.filter fun x => w x=d)).filter fun x => R.2 (R.1 x)=true).card
  · exact divide_remainder (M := N/2) w a d v z cover vz R wins (by omega) (by omega) both
  · let S : ((Fin L →o Fin 3) × (Fin 3 → Bool)) := ⟨R.1,fun i => !(R.2 i)⟩
    have flip1 (T : Finset (Fin L)) : (T.filter fun x => S.2 (S.1 x)=true)=(T.filter fun x => R.2 (R.1 x)=false) := by
      ext x; rw [mem_filter,mem_filter]; simp [S]
    have flip0 (T : Finset (Fin L)) : (T.filter fun x => S.2 (S.1 x)=false)=(T.filter fun x => R.2 (R.1 x)=true) := by
      ext x; rw [mem_filter,mem_filter]; simp [S]
    apply divide_remainder (M := N/2) w a d v z cover vz S _ _ _ both
    · rw [flip1]; omega
    · rw [flip0,vv]
    · rw [flip0,zz]

lemma three_labels (d v z : Fin 3) (dv : d≠v) (dz : d≠z) (vz : v≠z) :
    ({d,v,z} : Finset (Fin 3))=univ := by
  apply eq_univ_of_card
  simp [dv,dz,vz]

/-- Remove an affordable interval whenever one exists. The merged two - colour
theorem supplies the base case; only concentrated instances require H1 or H2. -/
lemma all_colours (three : H1) (many : H2) :
    ∀ (n : ℕ), 2 ≤ n → ∀ (N L : ℕ) (w : Fin L → Fin n), 0 < N →
      (∀ i, (univ.filter fun h => w h = i).card = N) → ∀ a : Fin n → ℕ, (∑ i,a i) ≤ N →
      ∃ (r : Fin L → Fin (2 * n - 2 + 1)) (o : Fin (2 * n - 2 + 1) → Fin n), Monotone r ∧
        ∀ i, a i ≤ (univ.filter fun h => w h = i ∧ o (r h) = i).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn N L w pos bal a budget
    by_cases two : n = 2
    · subst n
      have balance (i : Fin 2) :
          (univ.filter fun h : Fin L => h.val < (Fin.last L).val ∧ w h = i).card = N := by
        simpa using bal i
      obtain ⟨q,o,mon,zero,last,gain⟩ :=
        OMA.R_arxiv_1909_07141_R1_H1_R1.two_agent_word_quota N L w pos balance a budget
      obtain ⟨r,mr,spec⟩ := locate mon zero last
      exact ⟨r,o,mr, fun i => (gain i).trans_eq (gain_eq spec o i)⟩
    by_cases peel : ∃ (d : Fin n) (lo hi : Fin L), lo ≤ hi ∧ a d ≤ ((Icc lo hi).filter fun x => w x = d).card ∧
        ∀ i ≠ d, ((Icc lo hi).filter fun x => w x = i).card ≤ a d
    · obtain ⟨d,lo,hi,_,take,spare⟩ := peel
      exact lift_interval (by omega) w a bal budget d lo hi take spare
        (fun M m c positive cb b total => ih (n - 1) (by omega) (by omega) M m c positive cb b total)
    have obstructed (d : Fin n) (lo hi : Fin L) (order : lo ≤ hi)
        (take : a d ≤ ((Icc lo hi).filter fun x => w x = d).card) :
        ∃ i ≠ d, a d < ((Icc lo hi).filter fun x => w x = i).card := by
      by_contra! spare
      exact peel ⟨d,lo,hi,order,take,spare⟩
    have hard (i : Fin n) : 2 ≤ a i := by
      by_contra! low
      obtain ⟨z,hz⟩ := card_pos.mp (pos.trans_le (bal i).ge)
      have wz := (mem_filter.mp hz).2
      have take : a i ≤ ((Icc z z).filter fun x => w x = i).card := by
        simpa [Finset.filter_singleton,wz] using (show a i ≤ 1 by omega)
      obtain ⟨j,ne,bad⟩ := obstructed i z z le_rfl take
      simp [Finset.filter_singleton,wz,ne.symm] at bad
    by_cases h3 : n = 3
    · subst n
      have cover {d v z : Fin 3} (dv : d≠v) (dz : d≠z) (vz : v≠z) (i : Fin 3) :
          i=d ∨ i=v ∨ i=z := by
        have m : i∈({d,v,z} : Finset (Fin 3)) := three_labels d v z dv dz vz ▸ mem_univ _
        simpa only [mem_insert,mem_singleton] using m
      by_cases near : ∃ d v, d≠v ∧ a d≤a v ∧ a v≤a d+1+(N-∑ i,a i)
      · obtain ⟨d,v,dv,order,gap⟩ := near
        have other : ∀ d v : Fin 3, d≠v → ∃ z,d≠z ∧ v≠z := by decide
        obtain ⟨z,dz,vz⟩ := other d v dv
        have sum : (∑ i,a i)=a d+a v+a z := by
          rw [←three_labels d v z dv dz vz]; simp [dv,dz,vz,add_assoc]
        exact close_pair (k := max (a d) (a v-1)) w a d v z dz vz (cover dv dz vz) bal
          (by omega) (by omega) order (by omega)
      by_cases half : ∃ d, a d≤(N+1)/2 ∧ (∑ i ∈ univ.erase d,a i)≤N/2
      · obtain ⟨d,big,both⟩ := half
        have other : ∀ d : Fin 3, ∃ v z,d≠v ∧ d≠z ∧ v≠z := by decide
        obtain ⟨v,z,dv,dz,vz⟩ := other d
        have sum : (∑ i ∈ univ.erase d,a i)=a v+a z := by
          rw [←three_labels d v z dv dz vz]; simp [dv,dz,vz]
        rw [sum] at both
        exact half_pair w a d v z vz (cover dv dz vz) bal big both
      push Not at near half
      exact three N L w pos bal a budget hard obstructed near half
    · exact many n (by omega) N L w pos bal a budget hard obstructed

theorem main : H1 → H2 → OMA.R_arxiv_1909_07141_R1_H1_R1.H2 := by
  intro three many n hn N L w pos cnt balance a budget
  have bal (i : Fin n) : (univ.filter fun h => w h = i).card = N := by
    simpa [cnt] using balance i
  obtain ⟨r,o,mon,ok⟩ := all_colours three many n (by omega) N L w pos bal a budget
  obtain ⟨q,mq,z,last,spec⟩ := realize r mon
  exact ⟨q,o,mq,z,last, fun i => (ok i).trans_eq (gain_eq spec o i).symm⟩

end OMA.R_arxiv_1909_07141_R1_H1_R1_H2_R1

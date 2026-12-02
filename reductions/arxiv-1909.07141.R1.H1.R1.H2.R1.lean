import OMAReductions.R_arxiv_1909_07141_R1_H1_R1
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Fin

/-!
# Disproportionate division with concentrated demands
Give an interval to an owner when it satisfies their demand without taking
more than that demand from any other colour. A division of a balanced
subword of the remainder extends over the interval using at most two new
cuts. This leaves only instances in which every such interval is obstructed.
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
    · subst n; exact three N L w pos bal a budget hard obstructed
    · exact many n (by omega) N L w pos bal a budget hard obstructed

theorem main : H1 → H2 → OMA.R_arxiv_1909_07141_R1_H1_R1.H2 := by
  intro three many n hn N L w pos cnt balance a budget
  have bal (i : Fin n) : (univ.filter fun h => w h = i).card = N := by
    simpa [cnt] using balance i
  obtain ⟨r,o,mon,ok⟩ := all_colours three many n (by omega) N L w pos bal a budget
  obtain ⟨q,mq,z,last,spec⟩ := realize r mon
  exact ⟨q,o,mq,z,last, fun i => (ok i).trans_eq (gain_eq spec o i).symm⟩

end OMA.R_arxiv_1909_07141_R1_H1_R1_H2_R1

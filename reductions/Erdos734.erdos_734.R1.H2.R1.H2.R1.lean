import OMAReductions.R_Erdos734_erdos_734_R1_H2_R1
import Mathlib

/-!
The remaining sampling estimate for Erdős 734 splits into a one-dimensional square-window
estimate and a finite joint probability bound. Cinna Davis gives the underlying argument
on paper. See https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/windows/
and https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/restriction/.
-/

open Finset
namespace Erdos734Sample
variable {v : ℕ}

/-- Exact number of samples with a prescribed pattern on a set of exposed points. -/
theorem pattern_count (U A : Finset (Fin v)) (sub : A ⊆ U) (k : ℕ) :
    (((univ : Finset (Fin v)).powersetCard (A.card+k)).filter (fun S => S ∩ U = A)).card =
      (v-U.card).choose k := by
  classical
  let Q := ((univ : Finset (Fin v)) \ U).powersetCard k
  have away {B} (hB : B ∈ Q) : Disjoint A B := by
    apply disjoint_left.mpr
    intro x ha hb
    exact (mem_sdiff.mp ((mem_powersetCard.mp hB).1 hb)).2 (sub ha)
  have inv {B} (hB : B ∈ Q) : (A ∪ B) \ U = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact (mem_union.mp hx).resolve_left (fun ha => hn (sub ha))
    · intro hx
      exact mem_sdiff.mpr ⟨mem_union_right _ hx,(mem_sdiff.mp ((mem_powersetCard.mp hB).1 hx)).2⟩
  have eq : ((univ : Finset (Fin v)).powersetCard (A.card+k)).filter (fun S => S ∩ U = A) =
      Q.image (fun B => A ∪ B) := by
    ext S
    constructor
    · intro h
      obtain ⟨hs,ha⟩ := mem_filter.mp h
      have cnt := card_sdiff_add_card_inter S U
      rw [ha] at cnt
      have hs' := (mem_powersetCard.mp hs).2
      refine mem_image.mpr ⟨S \ U,mem_powersetCard.mpr ⟨?_,by omega⟩,?_⟩
      · intro x hx
        exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
      · rw [←ha]
        ext x
        simp only [mem_union,mem_inter,mem_sdiff]
        tauto
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
      · rw [card_union_of_disjoint (away hB),(mem_powersetCard.mp hB).2]
      · ext x
        constructor
        · intro hx
          obtain ⟨hu,hxU⟩ := mem_inter.mp hx
          exact (mem_union.mp hu).resolve_right (fun hb => (mem_sdiff.mp ((mem_powersetCard.mp hB).1 hb)).2 hxU)
        · exact fun hx => mem_inter.mpr ⟨mem_union_left _ hx,sub hx⟩
  rw [eq,card_image_of_injOn]
  · simp [Q,card_sdiff_of_subset]
  · intro B hB C hC same
    simpa only [inv hB,inv hC] using congrArg (fun X => X \ U) same

/-- Multiplying the sample count by the common weight of one n-sample factors it into
the weight of the exposed pattern and the outside binomial mass. -/
theorem pattern_weight (U A : Finset (Fin v)) (sub : A ⊆ U) {k : ℕ} (hk : k ≤ v-U.card)
    (p q : ℝ) :
    ((((univ : Finset (Fin v)).powersetCard (A.card+k)).filter (fun S => S ∩ U = A)).card : ℝ) *
      p^(A.card+k)*q^(v-(A.card+k)) =
      (p^A.card*q^(U.card-A.card)) *
      ((v-U.card).choose k * p^k*q^(v-U.card-k)) := by
  have h₁ := card_le_card sub
  have h₂ : U.card ≤ v := by simpa using card_le_univ U
  rw [pattern_count U A sub k, show v-(A.card+k)=(U.card-A.card)+(v-U.card-k) by omega,
    pow_add,pow_add]
  ring

end Erdos734Sample

/- Bounding the elementary symmetric sums that occur in binomial moments. -/
open Finset
namespace Erdos734Moment
variable {β : Type*} [DecidableEq β]

theorem es_insert {T : Finset β} {a : β} (ha : a ∉ T) (w : β → ℝ) (k : ℕ) :
    (∑ s ∈ (insert a T).powersetCard (k+1), ∏ j ∈ s, w j) = (∑ s ∈ T.powersetCard (k+1), ∏ j ∈ s, w j)+w a*(∑ s ∈ T.powersetCard k, ∏ j ∈ s, w j) := by
  classical
  have absent {s : Finset β} {l} (hs : s ∈ T.powersetCard l) : a ∉ s :=
    fun h => ha ((mem_powersetCard.mp hs).1 h)
  have dj : Disjoint (T.powersetCard (k+1)) ((T.powersetCard k).image (insert a)) := by
    apply disjoint_left.mpr
    intro s hs hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    exact absent hs (mem_insert_self ..)
  rw [powersetCard_succ_insert ha,sum_union dj,sum_image, mul_sum]
  · congr 1
    exact sum_congr rfl (fun u hu => prod_insert (absent hu))
  · intro s hs u hu eq
    simpa [absent hs,absent hu] using congrArg (fun X : Finset β => X.erase a) eq

/-- Repetitions and ordering can be added at a cost of a factor k!. -/
theorem elementary_bound (T : Finset β) (w : β → ℝ) (wn : ∀ i ∈ T, 0 ≤ w i) (k : ℕ) :
    (k.factorial:ℝ)*(∑ s ∈ T.powersetCard k, ∏ j ∈ s, w j) ≤ (∑ i ∈ T, w i)^k := by
  classical
  induction T using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => simp [powersetCard_eq_empty.mpr (show (∅ : Finset β).card < k+1 by simp)]
  | @insert a T ha ih =>
    have wa : 0 ≤ w a := wn a (mem_insert_self ..)
    have wh : ∀ i ∈ T, 0 ≤ w i := fun i hi => wn i (mem_insert_of_mem hi)
    have ws := sum_nonneg wh
    cases k with
    | zero => simp
    | succ k =>
      have first := ih wh (k+1)
      have second := ih wh k
      have lower := mul_le_mul_of_nonneg_left second
        (show (0:ℝ) ≤ ((k:ℝ)+1)*w a by positivity)
      have upper := pow_add_mul_le_add_pow ws (show 0 ≤ 2*(∑ i ∈ T, w i)+w a by positivity) (k+1)
      rw [es_insert ha, sum_insert ha,add_comm (w a)]
      push_cast at upper
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at first ⊢
      nlinarith only [first,lower,upper]

end Erdos734Moment

open Finset Filter
namespace Erdos734Moment


/-- The sum of the geometric failure budgets of all size classes is uniformly small. -/
theorem tail_sum (b n : ℕ) : (∑ t ∈ Icc 2 n, (2:ℝ)/2^(b+2*Nat.log 2 (t+2))) ≤ 8/2^b := by
  let f := fun i : ℕ => (1:ℝ)/((i:ℝ)+1)
  have step (t : ℕ) : (2:ℝ)/2^(b+2*Nat.log 2 (t+2)) ≤ (8/2^b)*(f t-f (t+1)) := by
    let j := Nat.log 2 (t+2)
    have ht : (t:ℝ)+2 ≤ 2*(2:ℝ)^j := by
      have hi := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t+2)).le
      rw [pow_succ,mul_comm] at hi
      exact_mod_cast hi
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (t:ℝ)+2) ht 2
    change (2:ℝ)/2^(b+2*j) ≤ _ 
    rw [pow_add,Nat.mul_comm 2 j,pow_mul]
    dsimp [f]
    push_cast
    field_simp
    nlinarith only [hs,(show 0 ≤ (t:ℝ)+2 by positivity)]
  have mono (t : ℕ) : 0 ≤ f t-f (t+1) := by
    dsimp [f]; push_cast; apply sub_nonneg.mpr; gcongr; linarith
  calc
    _ ≤ ∑ t ∈ Icc 2 n, (8/2^b)*(f t-f (t+1)) := sum_le_sum (fun t _ => step t)
    _ = (8/2^b)*(∑ t ∈ Icc 2 n, (f t-f (t+1))) := (mul_sum ..).symm
    _ ≤ (8/2^b)*(∑ t ∈ range (n+1), (f t-f (t+1))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg (fun t h => mem_range.mpr (by have := (mem_Icc.mp h).2; omega))
      exact fun t _ _ => mono t
    _ ≤ _ := by
      rw [sum_range_sub']
      have hn : 0 ≤ f (n+1) := by dsimp [f]; positivity
      have f0 : f 0 = 1 := by norm_num [f]
      rw [f0]; nlinarith only [mul_nonneg (show 0 ≤ (8:ℝ)/2^b by positivity) hn]

/-- Logarithmic tuple lengths have union of size at most half the ground set for
all sufficiently large v when each block has fourth power at most v cubed. -/
theorem order_small (b : ℕ) : ∃ N : ℕ, ∀ v ≥ N, ∀ t ≤ v, (2*(b+2*Nat.log 2 (t+2)))^4 ≤ v := by
  have rate := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 4 (by norm_num : (1:ℝ)<2)).bound
    (show (0:ℝ) < 1/(2*(2*((b:ℝ)+2))^4) by positivity)
  obtain ⟨J,hJ⟩ := eventually_atTop.1 rate
  refine ⟨max 2 (2^(max 1 J)),?_⟩
  intro v hv t ht
  let j := Nat.log 2 (v+2)
  have jlo : max 1 J ≤ j := Nat.le_log_of_pow_le (by decide) (by omega)
  have posj : 1 ≤ j := by omega
  have hj := hJ j (by omega)
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)^4),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^j)] at hj
  have hbound : 2*((2*(b+2))^4*j^4) ≤ 2^j := by
    have eq : (2:ℝ)*(2*((b:ℝ)+2))^4*(j:ℝ)^4 ≤ (2:ℝ)^j := by
      calc
        _ ≤ 2*(2*((b:ℝ)+2))^4*((1/(2*(2*((b:ℝ)+2))^4))*(2:ℝ)^j) :=
          mul_le_mul_of_nonneg_left hj (by positivity)
        _ = _ := by field_simp
    rw [←mul_assoc]
    exact_mod_cast eq
  have hi : 2^j ≤ v+2 := Nat.pow_log_le_self _ (by omega)
  have ord : (b+2*Nat.log 2 (t+2)) ≤ (b+2)*j := by
    have lj : Nat.log 2 (t+2) ≤ j := Nat.log_mono_right (by omega)
    have bb := Nat.mul_le_mul_left b posj
    nlinarith only [lj,bb]
  have vs : 2 ≤ v := by omega
  calc
    _ ≤ (2*((b+2)*j))^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 ord) _
    _ = (2*(b+2))^4*j^4 := by ring
    _ ≤ _ := by omega

end Erdos734Moment

open Finset
namespace Erdos734Moment

theorem marked_cost {v n R : ℕ} (nv : 4 ≤ n) (cover : v ≤ R*n)
    (W : Finset (Fin v)) (card : W.card=3) :
    v.choose n ≤ (2*R)^3 *
      (((univ : Finset (Fin v)).powersetCard n).filter (fun S => W ⊆ S)).card := by
  have eq : ((univ : Finset (Fin v)).powersetCard n).filter (fun S => W ⊆ S) =
    ((univ : Finset (Fin v)).powersetCard (W.card+(n-3))).filter (fun S => S∩W=W) := by
    rw [card,show 3+(n-3)=n by omega]
    ext; simp only [mem_filter,inter_eq_right]
  rw [eq,Erdos734Sample.pattern_count W W (Subset.rfl) (n-3),card]
  have cmp : v ≤ (2*R)*(n+1-3) := by
    have h := Nat.mul_le_mul_left R (show n ≤ 2*(n+1-3) by omega)
    nlinarith only [cover,h]
  have h₁ : v.descFactorial 3 ≤ v^3 := Nat.descFactorial_le_pow _ _
  have h₂ : (n+1-3)^3 ≤ n.descFactorial 3 := Nat.pow_sub_le_descFactorial _ _
  have h₃ : v.descFactorial 3 ≤ (2*R)^3 * n.descFactorial 3 := calc
    _ ≤ _ := h₁
    _ ≤ ((2*R)*(n+1-3))^3 := Nat.pow_le_pow_left cmp _
    _ = _ := mul_pow .. 
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at h₃
  have ratio : v.choose 3 ≤ (2*R)^3*n.choose 3 := by
    norm_num at h₃
    nlinarith only [h₃]
  apply Nat.le_of_mul_le_mul_right (c := n.choose 3) _ (Nat.choose_pos (by omega))
  calc
    _ = v.choose 3*(v-3).choose (n-3) := Nat.choose_mul (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ ratio
    _ = _ := by ring

theorem tuple_coverage {v h : ℕ} (T : Finset (Finset (Fin v))) (card : T.card=h)
    (size : ∀ B ∈ T, B.card^4 ≤ v^3) (ord : (2*h)^4 ≤ v) :
    2*(T.biUnion id).card ≤ v := by
  classical
  rcases T.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨B,hB,largest⟩ := T.exists_max_image Finset.card he
  have cover : (T.biUnion id).card ≤ h*B.card := calc
    _ ≤ ∑ C ∈ T, C.card := card_biUnion_le
    _ ≤ ∑ _C ∈ T, B.card := sum_le_sum largest
    _ = _ := by simp [card]
  have pow : ((2*h)*B.card)^4 ≤ v^4 := calc
    _ = (2*h)^4*B.card^4 := mul_pow .. 
    _ ≤ v*v^3 := Nat.mul_le_mul ord (size B hB)
    _ = _ := by ring
  have le : (2*h)*B.card ≤ v := (pow_le_pow_iff_left₀ (by omega) (by omega) (by decide : 4≠0)).mp pow
  calc
    _ ≤ 2*(h*B.card) := Nat.mul_le_mul_left 2 cover
    _ = _ := (Nat.mul_assoc ..).symm
    _ ≤ _ := le

end Erdos734Moment

namespace OMA.R_Erdos734_erdos_734_R1_H2_R1_H2_R1
open Finset Erdos734Moment

/-- Scalar square-window smoothing. Inputs are just nonnegative integer counts indexed
by size. No designs, joint events, or probability spaces occur in this assertion. -/
def H1 : Prop :=
  ∀ A R b : ℕ, ∃ C V : ℕ, ∀ v n : ℕ, V ≤ v → 2*n ≤ v → v ≤ R*n →
    ∀ t ∈ Icc 2 n, ∃ w : ℕ → ℝ, (∀ s, 0 ≤ w s) ∧
      (∀ s ≤ v, s^4 ≤ v^3 → ∀ j ≤ min (b+2*Nat.log 2 (t+2)) s, j ≤ t →
        (((s-min (b+2*Nat.log 2 (t+2)) s).choose (t-j):ℝ)*((n:ℝ)/v)^(t-j)*(1-(n:ℝ)/v)^((s-min (b+2*Nat.log 2 (t+2)) s)-(t-j))) ≤ w s) ∧
      ∀ c : ℕ → ℕ, (∀ j : ℕ, (∑ s ∈ Ico (j^2) ((j+1)^2), c s)^2 ≤ A*v*(2*j+1)^2) →
        ∑ s ∈ range (v+1), (c s:ℝ)*w s ≤ C*(Nat.sqrt v:ℝ)


/-- For a tuple of blocks covering at most half the points, the joint exact-size
sampling probability is bounded by twice a product of one-dimensional binomial
masses. A separate cap may be used for each original block size. -/
def H2 : Prop :=
  ∀ {v n : ℕ} (_hn₀ : 0 < n) (_hn : n < v)
    {H : Finset (Finset (Fin v))} (_design : H.IsPairwiseBalancedDesign)
    (T : Finset (Finset (Fin v))) (_ht : T ⊆ H) (_half : 2*(T.biUnion id).card ≤ v)
    (t : ℕ) (w : ℕ → ℝ) (_wn : ∀ s, 0 ≤ w s)
    (_caps : ∀ B ∈ T, ∀ j ≤ min T.card B.card, j ≤ t →
      (((B.card-min T.card B.card).choose (t-j):ℝ)*((n:ℝ)/v)^(t-j)*(1-(n:ℝ)/v)^((B.card-min T.card B.card)-(t-j))) ≤ w B.card),
    ((((univ : Finset (Fin v)).powersetCard n).filter
      (fun S => ∀ B ∈ T, (B∩S).card=t)).card : ℝ) / (v.choose n : ℝ) ≤
      2 * ∏ B ∈ T, w B.card

/-- A binomial moment of all small blocks is controlled by the sum of the
one-dimensional caps. The factorial from ordering distinct blocks cancels the
factorial in the Markov denominator. The division on the left is natural division. -/
theorem moment_tail (joint : H2) {v n : ℕ} (hn₀ : 0 < n) (hn : n < v)
    {H : Finset (Finset (Fin v))} (design : H.IsPairwiseBalancedDesign)
    (F : Finset (Finset (Fin v))) (sub : F ⊆ H) (t h m : ℕ) (hm : h ≤ m)
    (span : ∀ T ∈ F.powersetCard h, 2*(T.biUnion id).card ≤ v)
    (w : ℕ → ℝ) (wn : ∀ s, 0 ≤ w s)
    (caps : ∀ B ∈ F, ∀ j ≤ min h B.card, j ≤ t →
      (((B.card-min h B.card).choose (t-j):ℝ)*((n:ℝ)/v)^(t-j)*(1-(n:ℝ)/v)^((B.card-min h B.card)-(t-j))) ≤ w B.card)
    (small : 2*(∑ B ∈ F, w B.card) ≤ (m+1-h:ℕ)) :
    let P := (univ : Finset (Fin v)).powersetCard n
    (((∑ T ∈ F.powersetCard h,
      (P.filter (fun S => ∀ B ∈ T, (B ∩ S).card=t)).card) / (m.choose h) : ℕ) : ℝ) ≤
        (v.choose n : ℝ) * 2 / 2^h := by
  classical
  dsimp only
  let P := (univ : Finset (Fin v)).powersetCard n
  let ct := fun T : Finset (Finset (Fin v)) => (P.filter (fun S => ∀ B ∈ T, (B∩S).card=t)).card
  let weight := fun B : Finset (Fin v) => w B.card
  let C := (v.choose n : ℝ)*2
  have cn : 0 ≤ C := by dsimp [C]; positivity
  have pos : 0 < (v.choose n:ℝ) := by exact_mod_cast Nat.choose_pos hn.le
  have joint (T) (hT : T ∈ F.powersetCard h) : (ct T : ℝ) ≤ C * ∏ B ∈ T, weight B := by
    obtain ⟨incl,card⟩ := mem_powersetCard.mp hT
    have j := joint hn₀ hn design T (incl.trans sub) (span T hT) t w wn (by
      rw [card]; exact fun B hB => caps B (incl hB))
    have := (div_le_iff₀ pos).mp j
    simpa [C,ct,P,weight,mul_comm,mul_assoc,mul_left_comm] using this
  have tot : ((∑ T ∈ F.powersetCard h, ct T : ℕ) : ℝ) ≤ C * (∑ s ∈ F.powersetCard h, ∏ j ∈ s, weight j) := by
    rw [Nat.cast_sum]; rw [mul_sum]; exact sum_le_sum joint
  have slice := elementary_bound F weight (fun B _ => wn B.card) h
  have denom : (2:ℝ)^h * ((∑ B ∈ F, weight B)^h) ≤
      (h.factorial:ℝ)*(m.choose h:ℝ) := calc
    _ = (2*(∑ B ∈ F, weight B))^h := (mul_pow ..).symm
    _ ≤ ((m+1-h:ℕ):ℝ)^h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sum_nonneg fun B _ => wn B.card)) small _
    _ ≤ _ := by exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m h ▸ Nat.pow_sub_le_descFactorial m h)
  have mc : 0 < (m.choose h : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have fact : 0 < (h.factorial:ℝ) := by positivity
  change (((∑ T ∈ F.powersetCard h, ct T) / m.choose h : ℕ):ℝ) ≤ C / 2^h
  apply (Nat.cast_div_le (α:=ℝ)).trans
  apply (div_le_div_iff₀ mc (by positivity)).mpr
  apply le_of_mul_le_mul_left (a := (h.factorial:ℝ)) _ fact
  calc
    _ ≤ (h.factorial:ℝ)*(C * (∑ s ∈ F.powersetCard h, ∏ j ∈ s, weight j) * 2^h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tot (by positivity)) fact.le
    _ = C*(2^h*((h.factorial:ℝ)*(∑ s ∈ F.powersetCard h, ∏ j ∈ s, weight j))) := by ring
    _ ≤ C* (2^h*((∑ B ∈ F, weight B)^h)) := by gcongr
    _ ≤ C*((h.factorial:ℝ)*(m.choose h:ℝ)) := mul_le_mul_of_nonneg_left denom cn
    _ = _ := by ring


/-- The full finite sampling obligation of the published reduction follows from
one scalar estimate on shifted binomial masses in square windows. -/
theorem main : H1 → H2 → OMA.R_Erdos734_erdos_734_R1_H2_R1.H2 := by
  intro scalar joint
  classical
  intro A R
  let d := (2*R)^3
  let b := 8*d+1
  obtain ⟨C,V,scalar⟩ := scalar A R b
  obtain ⟨N,short⟩ := order_small b
  refine ⟨(2*C+1)^2,max V (max N (4*R+1)),?_⟩
  intro v n large lo hi H design windows W three
  have n4 : 4 ≤ n := by
    by_contra! hn
    have h := Nat.mul_le_mul_left R (show n ≤ 3 by omega)
    omega
  have npos : 0 < n := by omega
  have nv : n < v := by omega
  let P := (univ : Finset (Fin v)).powersetCard n
  let F := H.filter (fun B => B.card^4 ≤ v^3)
  let c := fun s => (F.filter (fun B => B.card=s)).card
  let m := (2*C+1)*Nat.sqrt v
  have win (j : ℕ) : (∑ s ∈ Ico (j^2) ((j+1)^2), c s)^2 ≤ A*v*(2*j+1)^2 := by
    have freq := sum_card_fiberwise_eq_card_filter F (Ico (j^2) ((j+1)^2)) Finset.card
    dsimp only [c]; rw [freq]
    apply le_trans _ (windows j)
    apply Nat.pow_le_pow_left
    apply card_le_card
    intro B hB
    obtain ⟨hf,hj⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨(mem_filter.mp hf).1,mem_Ico.mp hj⟩
  have ord (t) (ht : t ≤ n) : (2*(b+2*Nat.log 2 (t+2)))^4 ≤ v := short v (by omega) t (by omega)
  have hsmall (t) (ht : t ≤ n) : (b+2*Nat.log 2 (t+2)) ≤ Nat.sqrt v := by
    apply Nat.le_sqrt'.mpr
    have a := ord t ht
    have le : (b+2*Nat.log 2 (t+2))^2 ≤ (2*(b+2*Nat.log 2 (t+2)))^4 := by
      by_cases z : (b+2*Nat.log 2 (t+2))=0
      · simp [z]
      · have e := Nat.one_le_pow 2 (b+2*Nat.log 2 (t+2)) (by omega)
        nlinarith only [e, sq_nonneg (((b+2*Nat.log 2 (t+2)):ℤ)^2-1)] 
    exact le.trans a
  have hm : Nat.sqrt v ≤ m := by
    dsimp [m]; nlinarith only [Nat.zero_le (C*Nat.sqrt v)]
  refine ⟨m,?_,(fun t => b+2*Nat.log 2 (t+2)),(fun t ht => (hsmall t (mem_Icc.mp ht).2).trans hm),?_⟩
  · dsimp [m]; rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.sqrt_le' v)
  let J := Icc 2 n
  let cost := fun t => (∑ T ∈ F.powersetCard (b+2*Nat.log 2 (t+2)),
    (P.filter (fun S => ∀ B ∈ T, (B∩S).card=t)).card)/(m.choose (b+2*Nat.log 2 (t+2)))
  have tail (t) (ht : t ∈ J) : (cost t:ℝ) ≤ (v.choose n:ℝ)*2/2^(b+2*Nat.log 2 (t+2)) := by
    obtain ⟨w,wn,caps,bound⟩ := scalar v n (by omega) lo hi t ht
    have hist : (∑ B ∈ F, w B.card) ≤ C*(Nat.sqrt v:ℝ) := by
      have maps (B : Finset (Fin v)) (_ : B ∈ F) : B.card ∈ range (v+1) :=
        mem_range.mpr (by have e := card_le_univ B; simp only [Fintype.card_fin] at e; omega)
      simpa only [← sum_fiberwise_of_maps_to' maps w, sum_const,nsmul_eq_mul,c] using bound c win
    have hb := hsmall t (mem_Icc.mp ht).2
    apply moment_tail joint npos nv design F (filter_subset ..) t (b+2*Nat.log 2 (t+2)) m (hb.trans hm)
    · intro T hT
      obtain ⟨incl,card⟩ := mem_powersetCard.mp hT
      exact tuple_coverage T card (fun B h => (mem_filter.mp (incl h)).2) (ord t (mem_Icc.mp ht).2)
    · exact wn
    · intro B hB
      exact caps B.card (by simpa using card_le_univ B) (mem_filter.mp hB).2
    · have reserve : 2*C*Nat.sqrt v ≤ m+1-(b+2*Nat.log 2 (t+2)) := by
        dsimp [m]; rw [add_mul,one_mul]; omega
      have r : (2:ℝ)*C*(Nat.sqrt v:ℝ) ≤ (m+1-(b+2*Nat.log 2 (t+2)):ℕ) := by exact_mod_cast reserve
      exact (show 2*(∑ B ∈ F, w B.card) ≤ 2*C*(Nat.sqrt v:ℝ) by linarith only [hist]).trans r
  have sumBound : ((∑ t ∈ J, cost t : ℕ):ℝ) ≤ (v.choose n:ℝ)*(8/2^b) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ t ∈ J, (v.choose n:ℝ)*(2/2^(b+2*Nat.log 2 (t+2))) := sum_le_sum (fun t ht => by simpa only [mul_div_assoc] using tail t ht)
      _ = _ := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (tail_sum b n) (by positivity)
  let marked := (P.filter (fun S => W ⊆ S)).card
  have costMark : v.choose n ≤ d*marked := marked_cost n4 hi W three
  have mp : 0 < marked := by
    have := Nat.choose_pos nv.le
    by_contra! z; simp [Nat.eq_zero_of_le_zero z] at costMark; omega
  have powBig : 8*d < 2^b := by
    have h := Nat.lt_two_pow_self (n:=b)
    dsimp [b] at *; omega
  have fin : (v.choose n:ℝ)*(8/2^b) < (marked:ℝ) := by
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
    have cm : (v.choose n:ℝ) ≤ (d:ℝ)*marked := by exact_mod_cast costMark
    have pb : (8:ℝ)*d < 2^b := by exact_mod_cast powBig
    have pp := mul_lt_mul_of_pos_right pb (show 0 < (marked:ℝ) by exact_mod_cast mp)
    linarith only [cm,pp]
  exact_mod_cast sumBound.trans_lt fin


end OMA.R_Erdos734_erdos_734_R1_H2_R1_H2_R1

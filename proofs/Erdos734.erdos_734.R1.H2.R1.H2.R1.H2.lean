import OMAReductions.R_Erdos734_erdos_734_R1_H2_R1_H2_R1
import Mathlib

/-!
Exact-size sampling on a union of at most half the points costs a factor of at most two.
The conditional independence of the private portions of a tuple then gives the desired
product estimate. The exposure argument is due to Cinna Davis, as cited in the reduction.
Dümbgen, Samworth and Wellner give sharper hypergeometric density-ratio bounds in Theorem 2
of https://arxiv.org/abs/1905.03009.
-/
open Finset
namespace Erdos734Sample
variable {v n : ℕ}

/-- A bound on the maximum outside binomial mass relative to the full mass at n
gives domination for every event measurable on U. Use q = 1-p for probabilities. -/
theorem exact_vs_independent (U : Finset (Fin v)) (X : Finset (Finset (Fin v)))
    (hn : n ≤ v) {p q D : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : 0 ≤ D)
    (cap : ∀ k ≤ v-U.card, ((v-U.card).choose k : ℝ)*p^k*q^(v-U.card-k) ≤
      D*((v.choose n : ℝ)*p^n*q^(v-n))) :
    ((((univ : Finset (Fin v)).powersetCard n).filter (fun S => S ∩ U ∈ X)).card : ℝ) /
      (v.choose n : ℝ) ≤ D * ∑ A ∈ X, p^A.card * q^(U.card-A.card) := by
  classical
  let P := (univ : Finset (Fin v)).powersetCard n
  let F := fun A : Finset (Fin v) => P.filter (fun S => S ∩ U = A)
  let w := fun A : Finset (Fin v) => p^A.card * q^(U.card-A.card)
  let mass := p^n*q^(v-n)
  have eq : P.filter (fun S => S ∩ U ∈ X) = X.biUnion F := by
    ext S
    constructor
    · intro h
      obtain ⟨hs,hit⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨S ∩ U,hit,mem_filter.mpr ⟨hs,rfl⟩⟩
    · intro h
      obtain ⟨A,ha,hs⟩ := mem_biUnion.mp h
      obtain ⟨hP,id⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hP,id ▸ ha⟩
  have sep : (X : Set (Finset (Fin v))).PairwiseDisjoint F := by
    intro A _ B _ ne
    apply disjoint_left.mpr
    intro S ha hb
    exact ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have single (A) : ((F A).card : ℝ) * mass ≤ w A * (D*((v.choose n : ℝ)*mass)) := by
    rcases (F A).eq_empty_or_nonempty with he|⟨S,hs⟩
    · rw [he]; simp only [card_empty,Nat.cast_zero,zero_mul]
      dsimp [w,mass]; positivity
    obtain ⟨hP,e⟩ := mem_filter.mp hs
    have nc : S.card = n := (mem_powersetCard.mp hP).2
    have sub : A ⊆ U := e ▸ inter_subset_right
    let k := (S \ U).card
    have decomp : n = A.card+k := by
      have h := card_sdiff_add_card_inter S U
      rw [e,nc] at h; dsimp [k]; omega
    have sk : S \ U ⊆ (univ : Finset (Fin v)) \ U := by
      exact fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
    have hk : k ≤ v-U.card := by simpa [k,card_sdiff_of_subset] using card_le_card sk
    have weight : ((F A).card : ℝ)*mass = w A * ((v-U.card).choose k*p^k*q^(v-U.card-k)) := by
      dsimp [F,P,mass,w]
      rw [decomp,←mul_assoc,pattern_weight U A sub hk]
    rw [weight]
    exact mul_le_mul_of_nonneg_left (by simpa [mass,mul_assoc] using cap k hk) (by dsimp [w]; positivity)
  change ((P.filter _).card : ℝ) / (v.choose n : ℝ) ≤ D * ∑ A ∈ X, w A
  rw [eq,card_biUnion sep,Nat.cast_sum]
  apply (div_le_iff₀ (show 0 < (v.choose n : ℝ) by exact_mod_cast Nat.choose_pos hn)).mpr
  apply le_of_mul_le_mul_right (a := mass) _ (by dsimp [mass]; positivity)
  rw [sum_mul]
  calc
    _ ≤ ∑ A ∈ X, w A * (D*((v.choose n : ℝ)*mass)) := sum_le_sum fun A _ => single A
    _ = _ := by rw [←sum_mul]; ring

end Erdos734Sample


/- Finite binomial mass comparison under deletion of coordinates. -/

namespace Erdos734Binomial

noncomputable def mass (m k : ℕ) (p q : ℝ) : ℝ := m.choose k * p^k * q^(m-k)

theorem mass_nonneg (m k : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ mass m k p q := by unfold mass; positivity

/-- The ratio identity for adjacent success counts, written without division. -/
theorem adjacent {m k : ℕ} (hk : k < m) (p q : ℝ) :
    ((k:ℝ)+1)*q*mass m (k+1) p q = ((m:ℝ)-k)*p*mass m k p q := by
  have eq := Nat.choose_succ_right_eq m k
  have e : (m.choose (k+1):ℝ)*((k:ℝ)+1) = (m.choose k:ℝ)*((m:ℝ)-k) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk.le] using congrArg (Nat.cast : ℕ → ℝ) eq
  unfold mass
  rw [show m-k=m-(k+1)+1 by omega,pow_succ q,pow_succ p]
  linear_combination (p*p^k*q*q^(m-(k+1)))*e

/-- At an integer mean, the binomial probability attains its maximum there. -/
theorem mode {v n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (sum : p+q=1)
    (mean : (v:ℝ)*p=n) (hn : n ≤ v) {k : ℕ} (hk : k ≤ v) :
    mass v k p q ≤ mass v n p q := by
  have up (i : ℕ) (hi : i<n) : mass v i p q ≤ mass v (i+1) p q := by
    have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    have coef : ((i:ℝ)+1)*q ≤ ((v:ℝ)-i)*p := by
      nlinarith only [mean,sum,hi',hp,congrArg (fun x : ℝ => (i:ℝ)*x) sum]
    apply le_of_mul_le_mul_left (a := ((i:ℝ)+1)*q) _ (by positivity)
    rw [adjacent (hi.trans_le hn)]
    exact mul_le_mul_of_nonneg_right coef (mass_nonneg _ _ hp.le hq.le)
  have down (i : ℕ) (hi : n ≤ i) (hiv : i<v) : mass v (i+1) p q ≤ mass v i p q := by
    have hi' : (n:ℝ) ≤ i := by exact_mod_cast hi
    have coef : ((v:ℝ)-i)*p ≤ ((i:ℝ)+1)*q := by
      nlinarith only [mean,sum,hi',hq,congrArg (fun x : ℝ => (i:ℝ)*x) sum]
    apply le_of_mul_le_mul_left (a := ((i:ℝ)+1)*q) _ (by positivity)
    rw [adjacent hiv]
    exact mul_le_mul_of_nonneg_right coef (mass_nonneg _ _ hp.le hq.le)
  rcases le_total k n with h | h
  · exact Nat.decreasingInduction' (P := fun i => mass v i p q ≤ mass v n p q)
      (fun i hi _ ih => (up i hi).trans ih) h le_rfl
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (down i hi (by omega)).trans (ih (by omega))

/-- Delete a uniformly chosen trial. The two possible old success counts give a
positive interpolation identity for each mass at the smaller order. -/
theorem deletion {m k : ℕ} (hk : k ≤ m) {p q : ℝ} (sum : p+q=1) :
    ((m:ℝ)+1)*mass m k p q =
      ((m:ℝ)+1-k)*mass (m+1) k p q + ((k:ℝ)+1)*mass (m+1) (k+1) p q := by
  have e₁ : (m.choose k:ℝ)*((m:ℝ)+1) = ((m+1).choose k:ℝ)*((m:ℝ)+1-k) := by
    simpa only [Nat.cast_mul,Nat.cast_sub (show k ≤ m+1 by omega),Nat.cast_add,Nat.cast_one] using
      congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq m k)
  have e₂ : ((m:ℝ)+1)*(m.choose k:ℝ) = ((m+1).choose (k+1):ℝ)*((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  unfold mass
  rw [show m+1-k=(m-k)+1 by omega,show m+1-(k+1)=m-k by omega,pow_succ q,pow_succ p]
  linear_combination (p^k*q^(m-k)*q)*e₁ + (p^k*q^(m-k)*p)*e₂ -
    ((m+1:ℝ)*(m.choose k:ℝ)*p^k*q^(m-k))*sum

/-- A uniform envelope at v gives an envelope at every smaller m, with the
explicit factor (v+1)/(m+1). -/
theorem smaller {v : ℕ} {p q C : ℝ} (sum : p+q=1) (cap : ∀ j ≤ v, mass v j p q ≤ C)
    {m : ℕ} (hm : m ≤ v) :
    ∀ k ≤ m, ((m:ℝ)+1)*mass m k p q ≤ ((v:ℝ)+1)*C := by
  apply Nat.decreasingInduction' (P := fun l => ∀ k ≤ l, ((l:ℝ)+1)*mass l k p q ≤ ((v:ℝ)+1)*C) _ hm
  · intro k hk
    exact mul_le_mul_of_nonneg_left (cap k hk) (by positivity)
  · intro l _ _ ih k hk
    have h₁ := ih k (by omega)
    have h₂ := ih (k+1) (by omega)
    push_cast at h₁ h₂
    have hk' : (k:ℝ) ≤ l := by exact_mod_cast hk
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (l:ℝ)+1-k by linarith)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (k:ℝ)+1 by positivity)
    rw [deletion hk sum]
    apply le_of_mul_le_mul_left (a := (l:ℝ)+2) _ (by positivity)
    nlinarith only [h₃,h₄]

end Erdos734Binomial


open Finset
namespace Erdos734Sample
open Erdos734Binomial

/-- For an exact n-point sample, every event on a fixed set U has probability at
most (v+1)/(v-|U|+1) times its independent Bernoulli probability, at p=n/v. -/
theorem finite_population_bound {v n : ℕ} (hn₀ : 0 < n) (hn : n < v)
    (U : Finset (Fin v)) (X : Finset (Finset (Fin v))) :
    let p := (n:ℝ)/v
    ((((univ : Finset (Fin v)).powersetCard n).filter (fun S => S ∩ U ∈ X)).card : ℝ) /
      (v.choose n : ℝ) ≤ ((v:ℝ)+1)/((v-U.card:ℕ)+1:ℝ) *
        ∑ A ∈ X, p^A.card * (1-p)^(U.card-A.card) := by
  dsimp only
  let p := (n:ℝ)/v
  have vp : (0:ℝ) < v := by exact_mod_cast hn₀.trans hn
  have np : (0:ℝ) < n := by exact_mod_cast hn₀
  have hp : 0 < p := div_pos np vp
  have hp' : p < 1 := (div_lt_one vp).mpr (by exact_mod_cast hn)
  have hq : 0 < 1-p := sub_pos.mpr hp'
  have mean : (v:ℝ)*p=n := by dsimp [p]; field_simp
  have sum : p+(1-p)=1 := by ring
  let m := v-U.card
  apply exact_vs_independent U X hn.le hp hq (by positivity)
  intro k hk
  have upper := smaller sum (fun j hj => mode hp hq sum mean hn.le hj) (Nat.sub_le v U.card) k hk
  change mass m k p (1-p) ≤ ((v:ℝ)+1)/((m:ℝ)+1) * mass v n p (1-p)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  simpa only [mul_comm (mass m k p (1-p))] using upper

theorem half_population_bound {v n : ℕ} (hn₀ : 0 < n) (hn : n < v)
    (U : Finset (Fin v)) (X : Finset (Finset (Fin v))) (half : 2*U.card ≤ v) :
    let p := (n:ℝ)/v
    ((((univ : Finset (Fin v)).powersetCard n).filter (fun S => S ∩ U ∈ X)).card : ℝ) /
      (v.choose n : ℝ) ≤ 2 * ∑ A ∈ X, p^A.card * (1-p)^(U.card-A.card) := by
  dsimp only
  apply (finite_population_bound hn₀ hn U X).trans
  apply mul_le_mul_of_nonneg_right
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [Nat.cast_sub (by omega : U.card ≤ v)]
    have h : (2:ℝ)*U.card ≤ v := by exact_mod_cast half
    linarith
  · apply sum_nonneg
    intro A _
    have h : (n:ℝ)/v < 1 :=
      (div_lt_one (by exact_mod_cast hn₀.trans hn)).mpr (by exact_mod_cast hn)
    positivity

end Erdos734Sample


/- Finite-product Bernoulli expectations on disjoint sets of coordinates. -/
namespace Erdos734Cube
open Finset
variable {α : Type*} [DecidableEq α]

noncomputable def wt (U S : Finset α) (p q : ℝ) := p^S.card * q^(U.card-S.card)
noncomputable def avg (U : Finset α) (p q : ℝ) (f : Finset α → ℝ) :=
  ∑ S ∈ U.powerset, wt U S p q * f S

theorem norm (U : Finset α) {p q : ℝ} (h : p+q=1) :
    (∑ S ∈ U.powerset, wt U S p q) = 1 := by
  have eq := prod_add (fun _ : α => p) (fun _ : α => q) U
  simp only [h,prod_const_one,prod_const] at eq
  rw [eq]
  apply sum_congr rfl
  intro S hS
  simp [wt,card_sdiff_of_subset (mem_powerset.mp hS)]

theorem split (U V : Finset α) (h : Disjoint U V) (p q : ℝ) (f : Finset α → ℝ) :
    avg (U ∪ V) p q f =
      ∑ A ∈ U.powerset, wt U A p q * avg V p q (fun B => f (A ∪ B)) := by
  have left {A B : Finset α} (hA : A ⊆ U) (hB : B ⊆ V) : (A ∪ B) ∩ U = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨hab,hu⟩ := mem_inter.mp hx
      exact (mem_union.mp hab).resolve_right (fun hb => disjoint_left.mp h hu (hB hb))
    · exact fun hx => mem_inter.mpr ⟨mem_union_left _ hx,hA hx⟩
  have right {A B : Finset α} (hA : A ⊆ U) (hB : B ⊆ V) : (A ∪ B) ∩ V = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨hab,hv⟩ := mem_inter.mp hx
      exact (mem_union.mp hab).resolve_left (fun ha => disjoint_left.mp h (hA ha) hv)
    · exact fun hx => mem_inter.mpr ⟨mem_union_right _ hx,hB hx⟩
  have reconstruct {S : Finset α} (hs : S ⊆ U ∪ V) : (S ∩ U) ∪ (S ∩ V) = S := by
    ext x
    simp only [mem_union,mem_inter]
    exact ⟨fun h => h.elim And.left And.left,fun hx => (mem_union.mp (hs hx)).imp (And.intro hx) (And.intro hx)⟩
  unfold avg
  simp_rw [mul_sum]
  rw [←sum_product']
  apply sum_bij' (fun S _ => (S ∩ U,S ∩ V)) (fun AB _ => AB.1 ∪ AB.2)
  · intro S _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro AB hm
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp ha) (mem_powerset.mp hb))
  · intro S hS
    exact reconstruct (mem_powerset.mp hS)
  · rintro ⟨A,B⟩ he
    obtain ⟨hA,hB⟩ := mem_product.mp he
    exact Prod.ext (left (mem_powerset.mp hA) (mem_powerset.mp hB))
      (right (mem_powerset.mp hA) (mem_powerset.mp hB))
  · intro S hS
    have rebuild :=  reconstruct (mem_powerset.mp hS)
    have dj : Disjoint (S ∩ U) (S ∩ V) := h.mono inter_subset_right inter_subset_right
    have hc : S.card = (S ∩ U).card+(S ∩ V).card := by rw [←card_union_of_disjoint dj,rebuild]
    have comp : (U∪V).card-S.card = (U.card-(S∩U).card)+(V.card-(S∩V).card) := by
      rw [card_union_of_disjoint h,hc]
      have h₁ := card_le_card (show S ∩ U ⊆ U from inter_subset_right)
      have h₂ := card_le_card (show S ∩ V ⊆ V from inter_subset_right)
      omega
    dsimp only
    rw [rebuild]
    unfold wt
    rw [comp,hc]
    simp only [pow_add]
    ring

omit [DecidableEq α] in
/-- The exact probability of a single block furnishing d private successes. -/
theorem exact_card (U : Finset α) (p q : ℝ) (d : ℕ) :
    avg U p q (fun S => if S.card=d then 1 else 0) =
      U.card.choose d * p^d * q^(U.card-d) := by
  unfold avg
  simp only [mul_ite,mul_one,mul_zero,←sum_filter]
  have eq : U.powerset.filter (fun S => S.card=d) = U.powersetCard d := by ext; simp
  rw [eq]
  calc
    _ = ∑ _S ∈ U.powersetCard d, p^d*q^(U.card-d) :=
      sum_congr rfl fun S hS => by simp [wt,(mem_powersetCard.mp hS).2]
    _ = _ := by simp [mul_assoc]

end Erdos734Cube


open Finset
namespace Erdos734Cube
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem factor (T : Finset β) (V : β → Finset α) (p q : ℝ) (g : β → Finset α → ℝ)
    (sep : (T : Set β).PairwiseDisjoint V) :
    avg (T.biUnion V) p q (fun S => ∏ i ∈ T, g i (S ∩ V i)) =
      ∏ i ∈ T, avg (V i) p q (g i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [avg,wt]
  | @insert i T hi ih =>
    have sep' : (T : Set β).PairwiseDisjoint V := fun a ha b hb ne =>
      sep (mem_insert_of_mem ha) (mem_insert_of_mem hb) ne
    have dis (j) (hj : j ∈ T) : Disjoint (V i) (V j) :=
      sep (mem_insert_self ..) (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm
    have d := (disjoint_biUnion_right (V i) T V).mpr dis
    rw [biUnion_insert,split _ _ d,prod_insert hi,←ih sep']
    unfold avg
    rw [sum_mul]
    apply sum_congr rfl
    intro A hA
    rw [mul_assoc]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro B hB
    have ha := mem_powerset.mp hA
    have hb := mem_powerset.mp hB
    have left : (A ∪ B) ∩ V i = A := by
      rw [union_inter_distrib_right,inter_eq_left.mpr ha,
        disjoint_iff_inter_eq_empty.mp (d.symm.mono_left hb),union_empty]
    have right (j) (hj : j ∈ T) : (A ∪ B) ∩ V j = B ∩ V j := by
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp ((dis j hj).mono_left ha),empty_union]
    dsimp only
    rw [prod_insert hi,left,prod_congr rfl (fun j hj => congrArg (g j) (right j hj))]
    ring

end Erdos734Cube


open Finset
namespace Erdos734Cube
open Erdos734Binomial
variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem bin_shift (V : Finset α) (p q : ℝ) (a t : ℕ) :
    avg V p q (fun B => if a+B.card=t then 1 else 0) =
      if a ≤ t then mass V.card (t-a) p q else 0 := by
  by_cases h : a ≤ t
  · rw [if_pos h]
    change _ = (V.card.choose (t-a):ℝ)*p^(t-a)*q^(V.card-(t-a))
    rw [←exact_card V p q (t-a)]
    have eq (B : Finset α) : a+B.card=t ↔ B.card=t-a := by omega
    simp only [avg,eq]
  · have ne (B : Finset α) : ¬ a+B.card=t := by omega
    simp [avg,ne,h]

/-- Conditional on the points of E, the unexposed portions of the blocks
are disjoint. Scalar shifted-binomial caps therefore multiply. -/
theorem shared_points (T : Finset (Finset α)) (E : Finset α) (eIn : E ⊆ T.biUnion id)
    (sep : (T : Set (Finset α)).PairwiseDisjoint (fun B => B \ E))
    (t : ℕ) (w : Finset α → ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (one : p+q=1)
    (wn : ∀ B ∈ T, 0 ≤ w B)
    (cap : ∀ B ∈ T, ∀ j ≤ (B∩E).card, j ≤ t → mass (B \ E).card (t-j) p q ≤ w B) :
    avg (T.biUnion id) p q (fun S => ∏ B ∈ T, if (S∩B).card=t then 1 else 0) ≤
      ∏ B ∈ T, w B := by
  classical
  let V := fun B : Finset α => B \ E
  let U := T.biUnion V
  have dis : Disjoint E U := (disjoint_biUnion_right E T V).mpr (fun _ _ => disjoint_sdiff)
  have eq : T.biUnion id = E ∪ U := by
    ext x
    constructor
    · intro hx
      by_cases e : x ∈ E
      · exact mem_union_left _ e
      · obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hx
        exact mem_union_right _ (mem_biUnion.mpr ⟨B,hB,mem_sdiff.mpr ⟨hxB,e⟩⟩)
    · intro h
      rcases mem_union.mp h with e | r
      · exact eIn e
      · obtain ⟨B,hB,hx⟩ := mem_biUnion.mp r
        exact mem_biUnion.mpr ⟨B,hB,(mem_sdiff.mp hx).1⟩
  have cond (A) (hA : A ⊆ E) :
      avg U p q (fun S => ∏ B ∈ T, if ((A ∪ S)∩B).card=t then 1 else 0) ≤ ∏ B ∈ T, w B := by
    let g := fun (B Z : Finset α) => if (A∩B).card+Z.card=t then (1:ℝ) else 0
    have weights : avg U p q (fun S => ∏ B ∈ T, if ((A ∪ S)∩B).card=t then 1 else 0) =
        avg U p q (fun S => ∏ B ∈ T, g B (S∩V B)) := by
      apply sum_congr rfl
      intro S hS
      have sub := mem_powerset.mp hS
      have ds : Disjoint A S := dis.mono hA sub
      congr 1
      apply prod_congr rfl
      intro B _
      have er : S∩V B = S∩B := by
        ext x
        constructor
        · intro hx
          obtain ⟨hs,hb⟩ := mem_inter.mp hx
          exact mem_inter.mpr ⟨hs,(mem_sdiff.mp hb).1⟩
        · intro hx
          obtain ⟨hs,hb⟩ := mem_inter.mp hx
          exact mem_inter.mpr ⟨hs,mem_sdiff.mpr ⟨hb,fun hxE => disjoint_left.mp dis hxE (sub hs)⟩⟩
      dsimp [g]
      rw [er,union_inter_distrib_right,card_union_of_disjoint (ds.mono inter_subset_left inter_subset_left)]
    rw [weights,factor T V p q g sep]
    have ev (B) : avg (V B) p q (g B) =
        if (A∩B).card ≤ t then mass (V B).card (t-(A∩B).card) p q else 0 :=
      bin_shift (V B) p q (A∩B).card t
    apply prod_le_prod
    · intro B _
      rw [ev]; split <;> first | exact mass_nonneg _ _ hp hq | exact le_rfl
    · intro B hB
      rw [ev]; split
      · rename_i ht
        apply cap B hB _ _ ht
        exact card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2,hA (mem_inter.mp hx).1⟩)
      · exact wn B hB
  rw [eq,split E U dis]
  calc
    _ ≤ ∑ A ∈ E.powerset, wt E A p q * ∏ B ∈ T, w B := by
      apply sum_le_sum
      intro A hA
      exact mul_le_mul_of_nonneg_left (cond A (mem_powerset.mp hA)) (by dsimp [wt]; positivity)
    _ = _ := by rw [←sum_mul,norm E one,one_mul]

end Erdos734Cube


open Finset
namespace Erdos734Moment
open Erdos734Binomial Erdos734Cube Erdos734Sample DesignRestriction

/-- For a tuple of blocks covering at most half the points, the joint exact-size
sampling probability is bounded by twice a product of one-dimensional binomial
masses. A separate cap may be used for each original block size. -/
theorem tuple_bound {v n : ℕ} (hn₀ : 0 < n) (hn : n < v)
    {H : Finset (Finset (Fin v))} (design : H.IsPairwiseBalancedDesign)
    (T : Finset (Finset (Fin v))) (ht : T ⊆ H) (half : 2*(T.biUnion id).card ≤ v)
    (t : ℕ) (w : ℕ → ℝ) (wn : ∀ s, 0 ≤ w s)
    (caps : ∀ B ∈ T, ∀ j ≤ min T.card B.card, j ≤ t →
      mass (B.card-min T.card B.card) (t-j) ((n:ℝ)/v) (1-(n:ℝ)/v) ≤ w B.card) :
    ((((univ : Finset (Fin v)).powersetCard n).filter
      (fun S => ∀ B ∈ T, (B∩S).card=t)).card : ℝ) / (v.choose n : ℝ) ≤
      2 * ∏ B ∈ T, w B.card := by
  classical
  let U := T.biUnion id
  let P := (univ : Finset (Fin v)).powersetCard n
  let p := (n:ℝ)/v
  let q := 1-p
  let X := U.powerset.filter (fun A => ∀ B ∈ T, (A∩B).card=t)
  have sub (B) (hB : B ∈ T) : B ⊆ U := by
    intro x hx
    exact mem_biUnion.mpr ⟨B,hB,hx⟩
  have event : P.filter (fun S => S∩U ∈ X) = P.filter (fun S => ∀ B ∈ T, (B∩S).card=t) := by
    ext S
    simp only [X,mem_filter,mem_powerset]
    constructor
    · rintro ⟨hs,_,good⟩
      refine ⟨hs,fun B hB => ?_⟩
      simpa only [inter_assoc,inter_eq_right.mpr (sub B hB),inter_comm S B] using good B hB
    · rintro ⟨hs,good⟩
      refine ⟨hs,inter_subset_right,fun B hB => ?_⟩
      simpa only [inter_assoc,inter_eq_right.mpr (sub B hB),inter_comm S B] using good B hB
  have integral : (∑ A ∈ X, wt U A p q) =
      avg U p q (fun S => ∏ B ∈ T, if (S∩B).card=t then 1 else 0) := by
    unfold X avg
    rw [sum_filter]
    apply sum_congr rfl
    intro S _
    dsimp only
    by_cases yes : ∀ B ∈ T, (S∩B).card=t
    · rw [if_pos yes]
      rw [prod_eq_one (fun B hB => if_pos (yes B hB)),mul_one]
    · rw [if_neg yes]
      push Not at yes
      obtain ⟨B,hB,h⟩ := yes
      rw [prod_eq_zero hB (by simp [h]),mul_zero]
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by
    dsimp [q,p]
    have h : (n:ℝ)/v < 1 := (div_lt_one (by exact_mod_cast hn₀.trans hn)).mpr (by exact_mod_cast hn)
    linarith
  obtain ⟨E,inU,mark,sep⟩ := expose_tuple design T ht
  have ind := shared_points T E inU sep t (fun B => w B.card) hp hq
    (show p+q=1 by dsimp [q]; ring) (fun B _ => wn B.card) (by
      intro B hB j hj jt
      have count := card_sdiff_add_card_inter B E
      rw [mark B hB] at count hj
      rw [show (B \ E).card = B.card-min T.card B.card by omega]
      exact caps B hB j hj jt)
  have full := half_population_bound hn₀ hn U X half
  change ((P.filter (fun S => S∩U ∈ X)).card : ℝ)/(v.choose n : ℝ) ≤
    2*∑ A ∈ X, wt U A p q at full
  rw [event,integral] at full
  exact full.trans (mul_le_mul_of_nonneg_left ind (by norm_num))

end Erdos734Moment

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R1_H2_R1_H2_R1.H2 := by
  exact @Erdos734Moment.tuple_bound

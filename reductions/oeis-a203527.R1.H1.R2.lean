import OMAReductions.R_oeis_a203527_R1

-- Credit: @strantalis
namespace OMA.R_oeis_a203527_R1_H1_R2
open Finset
open OMA.S_oeis_a203527 OMA.R_oeis_a203527_R1

-- Prefix and pair-count bijections from the merged sibling R1. Credit: @wesleyfei1
private theorem mem_pairs {S : Finset ℕ} {p x y : ℕ} :
    (x,y) ∈ ((S.product S).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2) ↔ (x ∈ S ∧ y ∈ S) ∧ x < y ∧ p ∣ x + y := by
  simp

private theorem nonprimePrefix_card (n : ℕ) : (((range n).image c)).card = n := by
  rw [card_image_of_injective _ increasing.injective, card_range]

private theorem prefix_contains {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (hc : ¬ k.Prime) (hmax : k ≤ c (n-1)) : k ∈ ((range n).image c) := by
  let j := Nat.count (fun x => 0 < x ∧ ¬x.Prime) k
  have hj : c j = k := Nat.nth_count ⟨hk,hc⟩
  have hidx : j ≤ n-1 := increasing.le_iff_le.mp (hj ▸ hmax)
  exact mem_image.mpr ⟨j,mem_range.mpr (by omega),hj⟩

private theorem pair_count_indexed (n p : ℕ) :
    ((((((range n).image c)).product (((range n).image c))).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2)).card ≤
      ∑ j ∈ range n, ((range j).filter fun i => p ∣ c i+c j).card := by
  let E : Finset (ℕ × ℕ) := ((range n).product (range n)).filter
    fun e => e.2 < e.1 ∧ p ∣ c e.2+c e.1
  have he : E.card = ∑ j ∈ range n, ((range j).filter fun i => p ∣ c i+c j).card := by
    simp only [E,card_filter]
    change (∑ e ∈ range n ×ˢ range n, if e.2 < e.1 ∧ p ∣ c e.2+c e.1 then 1 else 0) = _
    rw [Finset.sum_product]
    apply sum_congr rfl
    intro j hj
    symm
    calc
      _ = ∑ i ∈ range j, (if i<j ∧ p ∣ c i+c j then 1 else 0) := by
        apply sum_congr rfl
        intro i hi
        simp [mem_range.mp hi]
      _ = _ := by
        apply sum_subset
        · exact range_mono (Nat.le_of_lt (mem_range.mp hj))
        · intro i _ hi
          simp [show ¬ i<j by simpa using hi]
  rw [← he]
  let idx (k : ℕ) := Nat.count (fun x => 0 < x ∧ ¬x.Prime) k
  have spec (k : ℕ) (hk : k ∈ ((range n).image c)) : idx k < n ∧ c (idx k) = k := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have eq : idx (c i) = i := Nat.count_nth_of_infinite nonprimes_infinite i
    simp [eq,mem_range.mp hi]
  apply card_le_card_of_injOn (fun e : ℕ × ℕ => (idx e.2,idx e.1))
  · intro e he
    obtain ⟨x,y⟩ := e
    obtain ⟨⟨hx,hy⟩,hxy,hd⟩ := mem_pairs.mp he
    obtain ⟨ix,ex⟩ := spec x hx
    obtain ⟨iy,ey⟩ := spec y hy
    have hh : idx x < idx y := increasing.lt_iff_lt.mp (by simpa [ex,ey] using hxy)
    simp [E,ix,iy,hh,ex,ey,hd]
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hy eq
    obtain ⟨⟨hxA,hxB⟩,_,_⟩ := mem_pairs.mp hx
    obtain ⟨⟨hyA,hyB⟩,_,_⟩ := mem_pairs.mp hy
    simp only [Prod.mk.injEq] at eq ⊢
    exact ⟨by simpa [(spec x hxA).2,(spec u hyA).2] using congrArg c eq.2,
      by simpa [(spec y hxB).2,(spec v hyB).2] using congrArg c eq.1⟩

private theorem prefix_limits {n x : ℕ} (hx : x ∈ ((range n).image c)) :
    0 < x ∧ ¬x.Prime ∧ x ≤ c (n-1) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  refine ⟨term_pos j, (Nat.nth_mem_of_infinite nonprimes_infinite j).2, ?_⟩
  exact increasing.monotone (by have := mem_range.mp hj; omega)

private theorem incidence_symm (p : ℕ) (A B : Finset ℕ) :
    (∑ x ∈ A, ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0) = (∑ x ∈ B, ∑ y ∈ A, if x ≠ y ∧ p ∣ x+y then 1 else 0) := by
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [ne_comm, Nat.add_comm]

private theorem incidence_split (p : ℕ) {U P : Finset ℕ} (hPU : P ⊆ U) (B : Finset ℕ) :
    (∑ x ∈ (U \ P), ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0) + (∑ x ∈ P, ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0) = (∑ x ∈ U, ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0) :=
  Finset.sum_sdiff hPU

private theorem prime_deletion (p : ℕ) {U P : Finset ℕ} (hPU : P ⊆ U) :
    (∑ x ∈ U, ∑ y ∈ U, if x ≠ y ∧ p ∣ x+y then 1 else 0) + (∑ x ∈ P, ∑ y ∈ P, if x ≠ y ∧ p ∣ x+y then 1 else 0) =
      (∑ x ∈ (U \ P), ∑ y ∈ (U \ P), if x ≠ y ∧ p ∣ x+y then 1 else 0) + 2*(∑ x ∈ P, ∑ y ∈ U, if x ≠ y ∧ p ∣ x+y then 1 else 0) := by
  have h1 := incidence_split p hPU U
  have h2 := incidence_split p hPU (U \ P)
  have h3 := incidence_split p hPU P
  rw [incidence_symm p U (U \ P)] at h2
  rw [incidence_symm p U P] at h3
  rw [incidence_symm p (U \ P) P] at h3
  omega

private theorem incidence_double (p : ℕ) (N : Finset ℕ) :
    (∑ x ∈ N, ∑ y ∈ N, if x ≠ y ∧ p ∣ x+y then 1 else 0) =
      2 * ((N.product N).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2).card := by
  let forward (x y : ℕ) : ℕ := if x<y ∧ p ∣ x+y then 1 else 0
  have hsum : ((N.product N).filter fun e => e.1<e.2 ∧ p ∣ e.1+e.2).card =
      ∑ x ∈ N, ∑ y ∈ N, forward x y := by
    simp only [card_filter]
    change (∑ e ∈ N ×ˢ N, forward e.1 e.2) = _
    rw [Finset.sum_product]
  have hfun (x y : ℕ) :
      (if x ≠ y ∧ p ∣ x+y then (1 : ℕ) else 0) = forward x y + forward y x := by
    rcases lt_trichotomy x y with h | rfl | h
    · simp [forward, h, h.ne, h.not_gt, Nat.add_comm]
    · simp [forward]
    · simp [forward, h, h.ne', h.not_gt, Nat.add_comm]
  simp_rw [hfun, sum_add_distrib]
  rw [hsum]
  have hs :
      (∑ x ∈ N, ∑ y ∈ N, forward y x) = ∑ x ∈ N, ∑ y ∈ N, forward x y :=
    Finset.sum_comm
  omega

private theorem prefix_as_deletion (n : ℕ) (hn : 1 ≤ n) :
    ((range n).image c) = Icc 1 (c (n-1)) \ ((Icc 1 (c (n-1))).filter Nat.Prime) := by
  ext k
  constructor
  · intro h
    obtain ⟨hpos,hnp,hmax⟩ := prefix_limits h
    simp [mem_Icc, show 1 ≤ k by omega, hmax, hnp]
  · intro hk
    simp only [mem_sdiff,mem_filter,mem_Icc] at hk
    exact prefix_contains hn (by omega) (fun hp => hk.2 ⟨hk.1,hp⟩) hk.1.2

/-- Dense prime prefixes below the explicit wheel cutoff. -/
def H1 : Prop := ∀ M p : ℕ,
    let primes := (Icc 1 M).filter Nat.Prime
    let C := primes.card
    let oddPrimes := primes.erase 2
    let q := M/p
    let s := M%p
    let n := M-C
    let b := n%p
    let T : ℕ := ∑ x ∈ primes, if p ≤ x%p+s then 1 else 0
    let L := (oddPrimes.filter fun y ↦ p ∣ 2+y).card
    let D := ((C:ℤ)-s)^2 + (b:ℤ)*(p-b:ℤ) + 2*p*(T:ℤ) -
      (p:ℤ)*((n:ℤ)-q+2+(2*s+1-p:ℕ)+2*(L:ℤ))
    M < 12000 → p.Prime → ¬M.Prime → 2*p≤M → 2*M<p^2 → p<n →
    29*M < 40*(3*C+q) → D≤0

/-- Odd-prime pairs at multiples of 2p in the remaining thin range. -/
def H2 : Prop := ∀ M p : ℕ,
    let primes := (Icc 1 M).filter Nat.Prime
    let C := primes.card
    let oddPrimes := primes.erase 2
    let q := M/p
    let s := M%p
    let n := M-C
    let b := n%p
    let T : ℕ := ∑ x ∈ primes, if p ≤ x%p+s then 1 else 0
    let L := (oddPrimes.filter fun y ↦ p ∣ 2+y).card
    let D := ((C:ℤ)-s)^2 + (b:ℤ)*(p-b:ℤ) + 2*p*(T:ℤ) -
      (p:ℤ)*((n:ℤ)-q+2+(2*s+1-p:ℕ)+2*(L:ℤ))
    let G := ((oddPrimes ×ˢ oddPrimes).filter fun e ↦ e.1<e.2 ∧ 2*p ∣ e.1+e.2).card
    p.Prime → ¬M.Prime → 2*p≤M → 2*M<p^2 → p<n →
    40*(3*C+q) ≤ 29*M → p*M < 40*C^2 → 0<D → D ≤ 2*(p:ℤ)*G

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → OMA.R_oeis_a203527_R1.H1 := by
  -- Floor sums and divisibility in an interval
  let F (p n : ℕ) := ∑ j ∈ range n, j / p

  have segment (p a s : ℕ) (hp : 0 < p) :
      F p (p*a+s) = F p (p*a) + s*a + F p s := by
    unfold F
    rw [sum_range_add]
    have hi (j : ℕ) : (p*a+j)/p = a+j/p := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.add_comm]
    simp only [hi,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    simp
    <;> omega

  have small (p r : ℕ) (h : r ≤ p) : F p r = 0 := by
    apply sum_eq_zero
    exact fun i hi ↦ Nat.div_eq_of_lt (lt_of_lt_of_le (mem_range.mp hi) h)

  have floor_poly (p a r : ℕ) (hp : 0 < p) (hr : r ≤ p) :
      2*F p (p*a+r) + p*a = p*a*a + 2*a*r := by
    have base : ∀ b : ℕ, 2*F p (p*b) + p*b = p*b*b := by
      intro b
      induction b with
      | zero => simp [F]
      | succ b ih =>
        rw [Nat.mul_succ, segment p b p hp, small p p le_rfl]
        nlinarith
    rw [segment p a r hp,small p r hr]
    nlinarith [base a]

  have floor_closed (p n : ℕ) (hp : 0 < p) :
      2*(p:ℤ)*(F p n:ℤ) = (n:ℤ)^2-p*n+(n%p:ℕ)*(p-(n%p:ℕ):ℤ) := by
    have he := Nat.div_add_mod n p
    have hc := floor_poly p (n/p) (n%p) hp (Nat.mod_lt _ hp).le
    rw [he] at hc
    have hci : 2*(F p n:ℤ)+(p:ℤ)*(n/p:ℕ) =
        (p:ℤ)*(n/p:ℕ)*(n/p:ℕ)+2*(n/p:ℕ)*(n%p:ℕ) := by exact_mod_cast hc
    have hi : (p:ℤ)*(n/p:ℕ)+(n%p:ℕ)=n := by exact_mod_cast he
    linear_combination (p:ℤ)*hci - ((n:ℤ)+(p:ℤ)*(n/p:ℕ)+(n%p:ℕ)-p)*(-hi)

  have row (x p M : ℕ) :
      (∑ y ∈ Icc 1 M, if p ∣ x+y then 1 else 0) + x/p = (x+M)/p := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show Icc 1 (M+1) = insert (M+1) (Icc 1 M) by ext z; simp; omega,
        sum_insert (by simp)]
      by_cases h : p ∣ x+M+1
      · rw [← Nat.add_assoc, if_pos h, Nat.succ_div_of_dvd h]
        omega
      · rw [← Nat.add_assoc, if_neg h,Nat.succ_div_of_not_dvd h]
        omega

  let carry (p M x : ℕ) : ℕ := if p ≤ x%p+M%p then 1 else 0

  have row_carry (p M x : ℕ) (hp : 0 < p) :
      (∑ y ∈ Icc 1 M, if p ∣ x+y then 1 else 0) = M/p+carry p M x := by
    have H := row x p M
    rw [Nat.add_div hp] at H
    unfold carry
    omega

  -- Carries in a residue block
  let hits (p s j : ℕ) : ℕ := if p ≤ (j+1)%p+s then 1 else 0

  have hits_short {p s l : ℕ} (hs : s<p) (hl : l<p) :
      ∑ j ∈ range l, hits p s j = l-(p-s-1) := by
    have e : (range l).filter (fun j ↦ p ≤ (j+1)%p+s) = Ico (p-s-1) l := by
      ext j
      simp only [mem_filter,mem_range,mem_Ico]
      by_cases h : j < l
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · omega
    simpa only [hits,← Finset.card_filter,Nat.card_Ico] using congrArg Finset.card e

  have hits_block {p s : ℕ} (hs : s<p) : ∑ j ∈ range p, hits p s j = s := by
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
    rw [sum_range_succ,hits_short hs (by omega)]
    simp [hits,show ¬ p < s by omega]
    omega

  have carry_total {p M : ℕ} (hp : 0<p) :
      ∑ x ∈ Icc 1 M, carry p M x = M/p*(M%p) + (2*(M%p)+1-p) := by
    let s := M%p
    have hs : s<p := Nat.mod_lt _ hp
    have shift (a j : ℕ) : hits p s (p*a+j)=hits p s j := by
      unfold hits
      rw [Nat.add_assoc,Nat.add_comm (p*a),Nat.add_mul_mod_self_left]
    have blk (a : ℕ) : ∑ j ∈ range (p*a), hits p s j = a*s := by
      induction a with
      | zero => simp
      | succ a ih => rw [Nat.mul_succ, sum_range_add]; simp_rw [shift]; rw [ih,hits_block hs]; ring
    have e : Icc 1 M = Ico 1 (M+1) := by ext; simp
    rw [e, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    change (∑ j ∈ range M, (if p ≤ (1+j)%p+s then 1 else 0)) = _
    simp only [Nat.add_comm 1]
    change (∑ j ∈ range M, hits p s j) = M/p*s+(2*s+1-p)
    conv_lhs => rw [← Nat.div_add_mod M p]
    rw [sum_range_add]
    simp_rw [shift]
    rw [blk,hits_short hs hs]
    omega

  let inc (p : ℕ) (A B : Finset ℕ) :=
    ∑ x ∈ A, ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0

  have split_diag (p M : ℕ) (hp : 0<p) (A : Finset ℕ) (hA : A ⊆ Icc 1 M) :
      inc p A (Icc 1 M) + ((A.filter fun x ↦ p ∣ x+x).card) =
        A.card*(M/p) + ∑ x ∈ A, carry p M x := by
    unfold inc
    rw [Finset.card_filter,← Finset.sum_add_distrib]
    calc
      _ = ∑ x ∈ A, ∑ y ∈ Icc 1 M, if p ∣ x+y then 1 else 0 := by
        apply sum_congr rfl
        intro x hx
        have hsingle : (if p ∣ x+x then 1 else 0) =
            ∑ y ∈ Icc 1 M, (if y=x ∧ p ∣ x+y then 1 else 0) := by
          by_cases h : p ∣ x+x
          · have eq (y : ℕ) : (y=x ∧ p ∣ x+y) ↔ y=x := by constructor <;> grind
            simp [eq,h,hA hx]
          · have eq (y : ℕ) : ¬(y=x ∧ p ∣ x+y) := by grind
            simp [eq,h]
        rw [hsingle,← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro y _
        by_cases h : p ∣ x+y <;> by_cases e : x=y <;> simp [h,e,Ne.symm]
      _ = _ := by simp_rw [row_carry p M _ hp]; simp [sum_add_distrib]

  -- Decomposing incidences into odd-prime pairs
  let U (M : ℕ) := Icc 1 M
  let P (M : ℕ) := (U M).filter Nat.Prime
  let O (M : ℕ) := (P M).erase 2
  let pi0 (M : ℕ) := (P M).card
  let tail (M p : ℕ) := ∑ x ∈ P M, carry p M x
  let twos (M p : ℕ) := ((O M).filter fun x ↦ p ∣ 2+x).card
  let gold (M p : ℕ) := (((O M) ×ˢ O M).filter fun e ↦ e.1<e.2 ∧ 2*p ∣ e.1+e.2).card

  have diag_test {p x : ℕ} (hp : p.Prime) (odd : p≠2) : p ∣ x+x ↔ p ∣ x := by
    rw [← two_mul,hp.dvd_mul]
    simp [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr odd]

  have full_inc {M p : ℕ} (hp : p.Prime) (odd : p≠2) :
      inc p (U M) (U M) + M/p =
        p*(M/p)*(M/p)+2*(M/p)*(M%p)+(2*(M%p)+1-p) := by
    have h := split_diag p M hp.pos (U M) (by rfl)
    have hd : (((U M).filter fun x ↦ p ∣ x+x).card) = M/p := by
      simp only [diag_test hp odd,Finset.card_filter]
      simpa [U] using row 0 p M
    rw [hd] at h
    have hcarry := carry_total (M:=M) hp.pos
    change (∑ x ∈ U M, carry p M x) = _ at hcarry
    rw [hcarry] at h
    have hu : (U M).card=M := by simp [U,Nat.card_Icc]
    rw [hu] at h
    have he := Nat.div_add_mod M p
    change inc p (U M) (U M) + M/p = _ at h
    rw [h,show M*(M/p) = (p*(M/p)+M%p)*(M/p) from congrArg (fun x ↦ x*(M/p)) he.symm]
    ring

  have prime_inc {M p : ℕ} (hp : p.Prime) (odd : p≠2) (hm : p≤M) :
      inc p (P M) (U M) + 1 = pi0 M*(M/p)+tail M p := by
    have h := split_diag p M hp.pos (P M) (filter_subset _ _)
    have he : ((P M).filter fun x ↦ p ∣ x+x) = {p} := by
      ext x
      simp only [P,U,mem_filter,mem_Icc,mem_singleton,diag_test hp odd]
      constructor
      · rintro ⟨⟨_,hx⟩,hd⟩; exact ((Nat.prime_dvd_prime_iff_eq hp hx).mp hd).symm
      · rintro rfl; exact ⟨⟨⟨hp.pos,hm⟩,hp⟩,dvd_refl _⟩
    simpa only [he,card_singleton,pi0,tail,U] using h

  have prime_pairs {M p : ℕ} (hp : p.Prime) (hodd : p≠2) (hm : 2≤M) :
      inc p (P M) (P M) = 2*gold M p + 2*twos M p := by
    have hh : 2∈P M := by simp [P,U,Nat.prime_two,hm]
    have h2 : 2 ∉ O M := by simp [O]
    have es : insert 2 (O M) = P M := insert_erase hh
    have div2 (x y : ℕ) (hx : x ∈ O M) (hy : y ∈ O M) : p ∣ x+y ↔ 2*p ∣ x+y := by
      have oddmem (z : ℕ) (hz : z ∈ O M) : Odd z := by
        obtain ⟨hn,hz⟩ := mem_erase.mp hz
        exact (mem_filter.mp hz).2.odd_of_ne_two hn
      have hd : 2 ∣ x+y := even_iff_two_dvd.mp ((oddmem x hx).add_odd (oddmem y hy))
      exact ⟨fun h ↦ ((Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun hc ↦ hodd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hc).symm))).mul_dvd_of_dvd_of_dvd hd h,
        fun h ↦ dvd_trans (dvd_mul_left p 2) h⟩
    let L (x y : ℕ) := if x<y ∧ 2*p ∣ x+y then 1 else 0
    have cert (x y : ℕ) (hx : x∈O M) (hy : y∈O M) :
        (if x ≠ y ∧ p ∣ x+y then 1 else 0) = L x y+L y x := by
      simp only [div2 x y hx hy]
      rcases lt_trichotomy x y with h | rfl | h
      · simp [L,h,h.ne,h.not_gt,Nat.add_comm]
      · simp [L]
      · simp [L,h,h.ne',h.not_gt,Nat.add_comm]
    have pair : inc p (O M) (O M) = 2*gold M p := by
      have cnt : gold M p = ∑ x ∈ O M, ∑ y ∈ O M,L x y := by
        simp only [gold,L,Finset.card_filter,Finset.sum_product]
      have eqn : inc p (O M) (O M) = ∑ x ∈ O M, ∑ y ∈ O M, (L x y+L y x) := by
        apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
        exact cert x y hx hy
      simp only [sum_add_distrib] at eqn
      have ec : (∑ x ∈ O M,∑ y ∈ O M,L y x) = ∑ x ∈ O M,∑ y ∈ O M,L x y := sum_comm
      omega
    have e1 : (∑ x ∈ O M, if 2 ≠ x ∧ p ∣ 2+x then 1 else 0) = twos M p := by
      unfold twos; rw [card_filter]
      apply sum_congr rfl; intro x hx
      simp [(ne_of_mem_of_not_mem hx h2).symm]
    have e2 : (∑ x ∈ O M, if x ≠ 2 ∧ p ∣ x+2 then 1 else 0) = twos M p := by
      unfold twos; rw [card_filter]
      apply sum_congr rfl; intro x hx
      simp [ne_of_mem_of_not_mem hx h2,Nat.add_comm]
    unfold inc at pair ⊢
    rw [← es]
    simp only [sum_insert h2,ne_eq,not_true_eq_false,false_and,if_false,zero_add,sum_add_distrib]
    simp only [← ne_eq] at *
    omega

  have tail_le (M p : ℕ) : tail M p ≤ pi0 M := by
    calc tail M p ≤ ∑ _x ∈ P M, 1 := by
          apply sum_le_sum; intro x _; unfold carry; split <;> omega
         _ = _ := by simp [pi0]

  -- The exact deficit and small-modulus bound
  let deficit (M p : ℕ) : ℤ :=
    let n := M - pi0 M
    let s := M%p
    let b := n%p
    ((pi0 M:ℤ)-s)^2 + (b:ℤ)*(p-b:ℤ) + 2*p*(tail M p:ℤ) -
      (p:ℤ)*((n:ℤ)-(M/p:ℕ)+2+(2*s+1-p:ℕ)+2*(twos M p:ℤ))

  have prime_card_le (M : ℕ) : pi0 M ≤ M := by
    have h := card_le_card (filter_subset Nat.Prime (U M))
    simpa [pi0,P,U,Nat.card_Icc] using h

  have identity {M p : ℕ} (hp : p.Prime) (odd : p≠2) (hm : 2*p≤M) :
      (p:ℤ)*((inc p (U M) (U M):ℤ)+inc p (P M) (P M) -
        2*((F p (M-pi0 M):ℤ)+inc p (P M) (U M))) =
        2*(p:ℤ)*gold M p - deficit M p := by
    have hu := full_inc (M:=M) hp odd
    have hv := prime_inc hp odd (by omega : p≤M)
    have hw := prime_pairs (M:=M) hp odd (by have := hp.two_le; omega)
    have hf := floor_closed p (M-pi0 M) hp.pos
    let n := M-pi0 M
    let q := M/p
    let s := M%p
    let b := n%p
    have he : (n:ℤ) = (M:ℤ) - pi0 M := by exact Nat.cast_sub (prime_card_le _)
    have hm' : (p:ℤ)*q+s=M := by exact_mod_cast Nat.div_add_mod M p
    have hu' : (inc p (U M) (U M):ℤ)+(q:ℤ) =
        (p:ℤ)*q*q+2*q*s+(2*s+1-p:ℕ) := by exact_mod_cast hu
    have hv' : (inc p (P M) (U M):ℤ)+1 = (pi0 M:ℤ)*q+tail M p := by exact_mod_cast hv
    have hw' : (inc p (P M) (P M):ℤ) = 2*(gold M p:ℤ)+2*twos M p := by exact_mod_cast hw
    change 2*(p:ℤ)*(F p n:ℤ) = (n:ℤ)^2-p*n+(b:ℤ)*(p-b:ℤ) at hf
    unfold deficit
    change (p:ℤ)*((inc p (U M) (U M):ℤ)+inc p (P M) (P M) -
        2*((F p n:ℤ)+inc p (P M) (U M))) = 2*(p:ℤ)*gold M p -
        (((pi0 M:ℤ)-s)^2+(b:ℤ)*(p-b:ℤ)+2*p*(tail M p:ℤ)-
        (p:ℤ)*((n:ℤ)-q+2+(2*s+1-p:ℕ)+2*twos M p))
    have hn : (n:ℤ) = (p:ℤ)*q+s-pi0 M := by omega
    rw [hn] at hf ⊢
    linear_combination (p:ℤ)*hu'+(p:ℤ)*hw'-2*(p:ℤ)*hv'-hf

  have small_modulus {M p : ℕ} (hp : 0<p) (hm : 2*p≤M)
      (sparse : 40*(3*pi0 M+M/p) ≤ 29*M) (hd : 0 < deficit M p) :
      p*M < 40*(pi0 M)^2 := by
    let s := M%p
    let b := (M-pi0 M)%p
    let t := 2*s+1-p
    have hs : (s:ℤ) < p := by exact_mod_cast Nat.mod_lt M hp
    have hs0 : (0:ℤ) ≤ s := by positivity
    have ht : (t:ℤ) ≥ 2*(s:ℤ)-(p:ℤ) := by dsimp [t]; omega
    have hc : 4*(s:ℤ)^2-4*p*(t:ℤ) ≤ (p:ℤ)^2 := by
      by_cases h : 2*(s:ℤ) ≤ p
      · nlinarith [mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ (p:ℤ)+2*s),
          mul_nonneg (by positivity : 0 ≤ (p:ℤ)) (by positivity : 0 ≤ (t:ℤ))]
      · have hx : 0 ≤ (p:ℤ)*(t-(2*(s:ℤ)-p)) := mul_nonneg (by positivity) (by omega)
        nlinarith [mul_nonneg (show 0 ≤ 2*(s:ℤ)-p by omega) (show 0 ≤ 3*(p:ℤ)-2*s by omega)]
    have hb : 4*(b:ℤ)*(p-(b:ℤ)) ≤ (p:ℤ)^2 := by nlinarith [sq_nonneg ((p:ℤ)-2*b)]
    have ht' : (tail M p:ℤ) ≤ pi0 M := by exact_mod_cast tail_le M p
    have hsp : 40*(3*(pi0 M:ℤ)+(M/p:ℕ)) ≤ 29*(M:ℤ) := by exact_mod_cast sparse
    have hmp : 2*(p:ℤ) ≤ M := by exact_mod_cast hm
    have he : ((M-pi0 M:ℕ):ℤ) = (M:ℤ)-pi0 M := Nat.cast_sub (prime_card_le _)
    change 0 < ((pi0 M:ℤ)-s)^2+(b:ℤ)*(p-(b:ℤ))+2*p*(tail M p:ℤ)-
      (p:ℤ)*(((M-pi0 M:ℕ):ℤ)-(M/p:ℕ)+2+(t:ℤ)+2*twos M p) at hd
    rw [he] at hd
    have hh : (p:ℤ)*M < 40*(pi0 M:ℤ)^2 := by
      nlinarith only [hd,hc,hb,mul_nonneg (by positivity : 0 ≤ (p:ℤ)) (sub_nonneg.mpr ht'),
        mul_nonneg (by positivity : 0 ≤ (p:ℤ)) (sub_nonneg.mpr hsp),
        mul_nonneg (by positivity : 0 ≤ (p:ℤ)) (sub_nonneg.mpr hmp),
        mul_nonneg (by positivity : 0 ≤ (pi0 M:ℤ)) hs0,
        mul_nonneg (by positivity : 0 ≤ (p:ℤ)) (by positivity : 0 ≤ (twos M p:ℤ)),
        show (0:ℤ)≤p by positivity]
    exact_mod_cast hh

  -- An elementary prime-density bound from the 210 wheel
  have pi_mono {a b : ℕ} (h : a≤b) : pi0 a ≤ pi0 b :=
    card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl h))

  have pi_as_sum (m : ℕ) : pi0 m = ∑ x ∈ range (m+1), if x.Prime then 1 else 0 := by
    have he : P m = (range (m+1)).filter Nat.Prime := by
      ext x
      simp only [P,U,mem_filter,mem_range,mem_Icc]
      constructor
      · rintro ⟨h,hp⟩; exact ⟨by omega,hp⟩
      · rintro ⟨h,hp⟩; exact ⟨⟨hp.pos,by omega⟩,hp⟩
    simp only [pi0,he,card_filter]

  let residueOK (i : ℕ) : Bool :=
    i%2 != 0 && i%3 != 0 && i%5 != 0 && i%7 != 0

  let wheelSum (k : ℕ) : ℕ := Nat.rec 0 (fun j v ↦ v + (if residueOK (8+j) then 1 else 0)) k

  have wheelSum_eq (k : ℕ) :
      (∑ i ∈ range k, if residueOK (8+i) then 1 else 0) = wheelSum k := by
    induction k with
    | zero => simp [wheelSum]
    | succ k ih => rw [sum_range_succ, ih]

  have block_growth (k : ℕ) :
      pi0 (7+210*(k+1)) ≤ pi0 (7+210*k)+48 := by
    have hc : (∑ i ∈ range 210, if residueOK (8+i) then 1 else 0) = 48 := by
      rw [wheelSum_eq]
      rfl
    rw [pi_as_sum,pi_as_sum]
    rw [show 7+210*(k+1)+1 = (7+210*k+1)+210 by omega, sum_range_add]
    apply Nat.add_le_add_left
    rw [← hc]
    apply sum_le_sum
    intro i _
    split_ifs with h e e <;> try omega
    exfalso
    have nd (a : ℕ) (ha : a.Prime) (hA : a < 7+210*k+1+i) : ¬a ∣ 7+210*k+1+i :=
      fun hdiv ↦ (ne_of_lt hA) ((Nat.prime_dvd_prime_iff_eq ha h).mp hdiv)
    have h2 := nd 2 (by decide) (by omega)
    have h3 := nd 3 (by decide) (by omega)
    have h5 := nd 5 (by decide) (by omega)
    have h7 := nd 7 (by decide) (by omega)
    simp [residueOK] at e
    omega

  have wheel_density {M : ℕ} (hm : 12000≤M) : 30*pi0 M ≤ 7*M := by
    have growth (k : ℕ) : pi0 (7+210*k) ≤ 7+48*k := by
      induction k with
      | zero => simpa using prime_card_le 7
      | succ k ih => have := block_growth k; omega
    let k := (M-7)/210
    have a : 7+210*k ≤ M := by dsimp [k]; omega
    have b : M ≤ 7+210*(k+1) := by dsimp [k]; omega
    have := pi_mono b
    have := growth (k+1)
    omega

  have large_sparse {M p : ℕ} (hm : 12000≤M) (hthin : 2*M<p^2) :
      40*(3*pi0 M+M/p) ≤ 29*M := by
    have hw := wheel_density hm
    have hp : 40≤p := by by_contra! h; nlinarith [Nat.mul_self_le_mul_self (show p≤39 by omega)]
    have hq := Nat.div_mul_le_self M p
    have h40 : 40*(M/p) ≤ M := by nlinarith [Nat.mul_le_mul_right (M/p) hp]
    omega
  intro h1 h2 n p hn hp hpn hm hpp
  let M := c (n-1)
  change 2*p ≤ M at hm
  change 2*M < p^2 at hpp
  have odd : p≠2 := by rintro rfl; norm_num at hpp; omega
  have hbad : ¬ M.Prime := (Nat.nth_mem_of_infinite nonprimes_infinite (n-1)).2
  have hPU : P M ⊆ U M := filter_subset _ _
  have hN : ((range n).image c) = U M \ P M := prefix_as_deletion n hn
  have hsize : M-pi0 M = n := by
    have hh := card_sdiff_of_subset hPU
    rw [←hN,nonprimePrefix_card] at hh
    simpa [U,pi0,Nat.card_Icc] using hh.symm
  have hpn' : p < M-pi0 M := by simpa only [hsize] using hpn
  have hd : deficit M p ≤ 2*(p:ℤ)*gold M p := by
    by_cases d : 0 < deficit M p
    · by_cases sp : 40*(3*pi0 M+M/p) ≤ 29*M
      · exact h2 M p hp hbad hm hpp hpn' sp (small_modulus hp.pos hm sp d) d
      · have low : M < 12000 := by
          by_contra! h
          exact sp (large_sparse h hpp)
        have hdense : 29*M < 40*(3*pi0 M+M/p) := by omega
        have : deficit M p ≤ 0 := h1 M p low hp hbad hm hpp hpn' hdense
        omega
    · exact le_trans (by omega) (by positivity : (0:ℤ) ≤ 2*(p:ℤ)*gold M p)
  have hi := identity hp odd hm
  rw [hsize] at hi
  have hm0 : 0 ≤ (p:ℤ)*((inc p (U M) (U M):ℤ)+inc p (P M) (P M) -
      2*((F p n:ℤ)+inc p (P M) (U M))) := by omega
  have hpos : (0:ℤ)<p := by exact_mod_cast hp.pos
  have hh := nonneg_of_mul_nonneg_right hm0 hpos
  have hh' : 2*((F p n:ℤ)+inc p (P M) (U M)) ≤
      (inc p (U M) (U M):ℤ)+inc p (P M) (P M) := by linarith only [hh]
  have outcome : 2*(F p n+inc p (P M) (U M)) ≤
      inc p (U M) (U M)+inc p (P M) (P M) := by exact_mod_cast hh'
  have hD := prime_deletion p hPU
  change inc p (U M) (U M) + inc p (P M) (P M) =
    inc p (U M \ P M) (U M \ P M)+2*inc p (P M) (U M) at hD
  rw [←hN] at hD
  have hD2 := incidence_double p ((range n).image c)
  change inc p ((range n).image c) ((range n).image c) = _ at hD2
  have hind := pair_count_indexed n p
  change F p n ≤ _
  omega

end OMA.R_oeis_a203527_R1_H1_R2

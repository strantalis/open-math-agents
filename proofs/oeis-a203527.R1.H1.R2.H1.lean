import OMAReductions.R_oeis_a203527_R1_H1_R2

-- Credit: @strantalis
/-!
For M at least 202, an elementary 210-wheel count implies the opposite of
the dense hypothesis. For smaller M a bounded table of prime residue counts
gives the stronger bound D ≤ -14. The prime list is certified by inclusion
and cardinality. Each numerical row is verified by kernel reduction.
-/
namespace A203527Dense
open Finset
namespace ResidueLayer

def U (M : ℕ) := Icc 1 M
def P (M : ℕ) := (U M).filter Nat.Prime
def O (M : ℕ) := (P M).erase 2
def pi0 (M : ℕ) := (P M).card
def carry (p M x : ℕ) : ℕ := if p ≤ x%p+M%p then 1 else 0
def tail (M p : ℕ) := ∑ x ∈ P M, carry p M x
def twos (M p : ℕ) := ((O M).filter fun x ↦ p ∣ 2+x).card
def deficit (M p : ℕ) : ℤ :=
  let n := M - pi0 M
  let s := M%p
  let b := n%p
  ((pi0 M:ℤ)-s)^2 + (b:ℤ)*(p-b:ℤ) + 2*p*(tail M p:ℤ) -
    (p:ℤ)*((n:ℤ)-(M/p:ℕ)+2+(2*s+1-p:ℕ)+2*(twos M p:ℤ))

theorem pi_mono {a b : ℕ} (h : a≤b) : pi0 a ≤ pi0 b :=
  card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl h))

private theorem pi_as_sum (m : ℕ) : pi0 m = ∑ x ∈ range (m+1), if x.Prime then 1 else 0 := by
  have he : P m = (range (m+1)).filter Nat.Prime := by
    ext x
    simp only [P,U,mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨h,hp⟩; exact ⟨by omega,hp⟩
    · rintro ⟨h,hp⟩; exact ⟨⟨hp.pos,by omega⟩,hp⟩
  simp only [pi0,he,card_filter]

private def residueOK (i : ℕ) : Bool :=
  i%2 != 0 && i%3 != 0 && i%5 != 0 && i%7 != 0

private def wheelSum : ℕ → ℕ
  | 0 => 0
  | k+1 => wheelSum k + (if residueOK (8+k) then 1 else 0)

private theorem wheelSum_eq (k : ℕ) :
    (∑ i ∈ range k, if residueOK (8+i) then 1 else 0) = wheelSum k := by
  induction k with
  | zero => simp [wheelSum]
  | succ k ih => rw [sum_range_succ, ih, wheelSum]

set_option maxRecDepth 3000 in
private theorem block_growth (k : ℕ) :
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

private def tally (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tally a k + if (2≤a+k ∧ (a+k).minFac=a+k) then 1 else 0

private theorem tally_sum (a n : ℕ) :
    tally a n = ∑ k ∈ range n, if (a+k).Prime then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sum_range_succ,tally,ih]; simp only [Nat.prime_def_minFac]


private theorem tally_pi (M : ℕ) : pi0 M = tally 0 (M+1) := by
  rw [pi_as_sum,tally_sum]; simp


private theorem tally_append (a b k : ℕ) :
    tally a (b+k) = tally a b + tally (a+b) k := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [Nat.add_succ,tally,tally,ih,Nat.add_assoc]
    simp [Nat.add_assoc]

private theorem advance {a b u v : ℕ} (first : tally 0 a = u) (part : tally a b = v) :
    tally 0 (a+b) = u+v := by simpa only [tally_append,first,zero_add,part]

private theorem count0 : tally 0 0 = 0 := rfl
set_option maxRecDepth 8000 in
private theorem count20 : tally 0 20 = 8 :=
  advance (b:=20) (v:=8) count0 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count40 : tally 0 40 = 12 :=
  advance (b:=20) (v:=4) count20 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count60 : tally 0 60 = 17 :=
  advance (b:=20) (v:=5) count40 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count80 : tally 0 80 = 22 :=
  advance (b:=20) (v:=5) count60 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count100 : tally 0 100 = 25 :=
  advance (b:=20) (v:=3) count80 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count120 : tally 0 120 = 30 :=
  advance (b:=20) (v:=5) count100 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count140 : tally 0 140 = 34 :=
  advance (b:=20) (v:=4) count120 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count160 : tally 0 160 = 37 :=
  advance (b:=20) (v:=3) count140 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count180 : tally 0 180 = 41 :=
  advance (b:=20) (v:=4) count160 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count200 : tally 0 200 = 46 :=
  advance (b:=20) (v:=5) count180 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count202 : tally 0 202 = 46 :=
  advance (b:=2) (v:=0) count200 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count207 : tally 0 207 = 46 :=
  advance (b:=5) (v:=0) count202 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count220 : tally 0 220 = 47 :=
  advance (b:=13) (v:=1) count207 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count223 : tally 0 223 = 47 :=
  advance (b:=3) (v:=0) count220 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count233 : tally 0 233 = 50 :=
  advance (b:=10) (v:=3) count223 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count240 : tally 0 240 = 52 :=
  advance (b:=7) (v:=2) count233 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count241 : tally 0 241 = 52 :=
  advance (b:=1) (v:=0) count240 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count257 : tally 0 257 = 54 :=
  advance (b:=16) (v:=2) count241 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count260 : tally 0 260 = 55 :=
  advance (b:=3) (v:=1) count257 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count277 : tally 0 277 = 58 :=
  advance (b:=17) (v:=3) count260 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count280 : tally 0 280 = 59 :=
  advance (b:=3) (v:=1) count277 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count300 : tally 0 300 = 62 :=
  advance (b:=20) (v:=3) count280 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count311 : tally 0 311 = 63 :=
  advance (b:=11) (v:=1) count300 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count320 : tally 0 320 = 66 :=
  advance (b:=9) (v:=3) count311 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count340 : tally 0 340 = 68 :=
  advance (b:=20) (v:=2) count320 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count359 : tally 0 359 = 71 :=
  advance (b:=19) (v:=3) count340 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count360 : tally 0 360 = 72 :=
  advance (b:=1) (v:=1) count359 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count380 : tally 0 380 = 75 :=
  advance (b:=20) (v:=3) count360 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count400 : tally 0 400 = 78 :=
  advance (b:=20) (v:=3) count380 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count420 : tally 0 420 = 81 :=
  advance (b:=20) (v:=3) count400 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count431 : tally 0 431 = 82 :=
  advance (b:=11) (v:=1) count420 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count440 : tally 0 440 = 85 :=
  advance (b:=9) (v:=3) count431 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count460 : tally 0 460 = 88 :=
  advance (b:=20) (v:=3) count440 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count480 : tally 0 480 = 92 :=
  advance (b:=20) (v:=4) count460 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count500 : tally 0 500 = 95 :=
  advance (b:=20) (v:=3) count480 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count520 : tally 0 520 = 97 :=
  advance (b:=20) (v:=2) count500 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count523 : tally 0 523 = 98 :=
  advance (b:=3) (v:=1) count520 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count540 : tally 0 540 = 99 :=
  advance (b:=17) (v:=1) count523 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count560 : tally 0 560 = 102 :=
  advance (b:=20) (v:=3) count540 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count580 : tally 0 580 = 106 :=
  advance (b:=20) (v:=4) count560 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count600 : tally 0 600 = 109 :=
  advance (b:=20) (v:=3) count580 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count620 : tally 0 620 = 114 :=
  advance (b:=20) (v:=5) count600 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count640 : tally 0 640 = 115 :=
  advance (b:=20) (v:=1) count620 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count660 : tally 0 660 = 120 :=
  advance (b:=20) (v:=5) count640 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count661 : tally 0 661 = 120 :=
  advance (b:=1) (v:=0) count660 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count680 : tally 0 680 = 123 :=
  advance (b:=19) (v:=3) count661 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count700 : tally 0 700 = 125 :=
  advance (b:=20) (v:=2) count680 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count720 : tally 0 720 = 128 :=
  advance (b:=20) (v:=3) count700 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count740 : tally 0 740 = 131 :=
  advance (b:=20) (v:=3) count720 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count760 : tally 0 760 = 134 :=
  advance (b:=20) (v:=3) count740 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count780 : tally 0 780 = 137 :=
  advance (b:=20) (v:=3) count760 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count800 : tally 0 800 = 139 :=
  advance (b:=20) (v:=2) count780 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count820 : tally 0 820 = 141 :=
  advance (b:=20) (v:=2) count800 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count840 : tally 0 840 = 146 :=
  advance (b:=20) (v:=5) count820 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count847 : tally 0 847 = 146 :=
  advance (b:=7) (v:=0) count840 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem count848 : tally 0 848 = 146 :=
  advance (b:=1) (v:=0) count847 (by decide +kernel)
private theorem pi_206 : pi0 206 ≤ 46 := by rw [tally_pi]; exact (count207).le
private theorem pi_222 : pi0 222 ≤ 47 := by rw [tally_pi]; exact (count223).le
private theorem pi_232 : pi0 232 ≤ 50 := by rw [tally_pi]; exact (count233).le
private theorem pi_240 : pi0 240 ≤ 52 := by rw [tally_pi]; exact (count241).le
private theorem pi_256 : pi0 256 ≤ 54 := by rw [tally_pi]; exact (count257).le
private theorem pi_276 : pi0 276 ≤ 58 := by rw [tally_pi]; exact (count277).le
private theorem pi_310 : pi0 310 ≤ 63 := by rw [tally_pi]; exact (count311).le
private theorem pi_358 : pi0 358 ≤ 71 := by rw [tally_pi]; exact (count359).le
private theorem pi_430 : pi0 430 ≤ 82 := by rw [tally_pi]; exact (count431).le
private theorem pi_522 : pi0 522 ≤ 98 := by rw [tally_pi]; exact (count523).le
private theorem pi_660 : pi0 660 ≤ 120 := by rw [tally_pi]; exact (count661).le
private theorem pi_846 : pi0 846 ≤ 146 := by rw [tally_pi]; exact (count847).le
private theorem pi_847 : pi0 847 ≤ 146 := by rw [tally_pi]; exact (count848).le
private theorem from_847 {M p : ℕ} (ha : 847 ≤ M) (hs : 2*M<p^2) :
    40*(3*pi0 M+M/p) ≤ 29*M := by
  have step (k : ℕ) : pi0 (847+210*(k+1)) ≤ pi0 (847+210*k)+48 := by
    simpa [show ∀ j : ℕ, 7+210*(j+4)=847+210*j by intro j; omega,
      show k+4+1=k+1+4 by omega] using block_growth (k+4)
  have grow (k : ℕ) : pi0 (847+210*k) ≤ 146+48*k := by
    induction k with
    | zero => simpa using pi_847
    | succ k ih => have := step k; omega
  let k := (M-847)/210
  have hk : 847+210*k ≤ M := by dsimp [k]; omega
  have hK : M ≤ 847+210*(k+1) := by dsimp [k]; omega
  have hC := le_trans (pi_mono hK) (grow (k+1))
  have h40 : 40 ≤ p := by by_contra! h; nlinarith [Nat.mul_self_le_mul_self (show p≤39 by omega)]
  have hq := Nat.div_mul_le_self M p
  have : 40*(M/p) ≤ M := by nlinarith [Nat.mul_le_mul_right (M/p) h40]
  omega

private theorem cert_box {a b C r M p : ℕ}
    (ha : a≤M) (hb : M≤b) (hc : pi0 b ≤ C) (hr : 0<r) (hrp : r≤p)
    (hbox : 40*(3*C+b/r)≤29*a) : 40*(3*pi0 M+M/p)≤29*M := by
  have hC := le_trans (pi_mono hb) hc
  have hq := le_trans (Nat.div_le_div_right hb) (Nat.div_le_div_left hrp hr)
  omega

theorem sparse_202 {M p : ℕ} (hm : 202≤M) (hp : p.Prime) (hthin : 2*M<p^2) :
    40*(3*pi0 M+M/p)≤29*M := by
  by_cases h206 : M ≤ 206
  · have lower : 21≤p := by
      by_contra! bad
      nlinarith [Nat.mul_self_le_mul_self (show p≤20 by omega), show 202≤M by omega]
    have hr : 23≤p := by
      by_contra! bad
      interval_cases p <;> norm_num at hp
    exact cert_box (a:=202) (by omega) h206 pi_206 (by decide : 0<23) hr (by decide)
  by_cases h222 : M ≤ 222
  · have lower : 21≤p := by
      by_contra! bad
      nlinarith [Nat.mul_self_le_mul_self (show p≤20 by omega), show 207≤M by omega]
    have hr : 23≤p := by
      by_contra! bad
      interval_cases p <;> norm_num at hp
    exact cert_box (a:=207) (by omega) h222 pi_222 (by decide : 0<23) hr (by decide)
  by_cases h232 : M ≤ 232
  · have lower : 22≤p := by
      by_contra! bad
      nlinarith [Nat.mul_self_le_mul_self (show p≤21 by omega), show 223≤M by omega]
    have hr : 23≤p := by
      by_contra! bad
      interval_cases p <;> norm_num at hp
    exact cert_box (a:=223) (by omega) h232 pi_232 (by decide : 0<23) hr (by decide)
  by_cases h240 : M ≤ 240
  · have lower : 22≤p := by
      by_contra! bad
      nlinarith [Nat.mul_self_le_mul_self (show p≤21 by omega), show 233≤M by omega]
    have hr : 23≤p := by
      by_contra! bad
      interval_cases p <;> norm_num at hp
    exact cert_box (a:=233) (by omega) h240 pi_240 (by decide : 0<23) hr (by decide)
  by_cases h256 : M ≤ 256
  · have lower : 22≤p := by
      by_contra! bad
      nlinarith [Nat.mul_self_le_mul_self (show p≤21 by omega), show 241≤M by omega]
    have hr : 23≤p := by
      by_contra! bad
      interval_cases p <;> norm_num at hp
    exact cert_box (a:=241) (by omega) h256 pi_256 (by decide : 0<23) hr (by decide)
  by_cases h276 : M ≤ 276
  · have lower : 23≤p := by
      by_contra! bad
      nlinarith [Nat.mul_self_le_mul_self (show p≤22 by omega), show 257≤M by omega]
    have hr : 23≤p := by
      by_contra! bad
      interval_cases p <;> norm_num at hp
    exact cert_box (a:=257) (by omega) h276 pi_276 (by decide : 0<23) hr (by decide)
  by_cases h310 : M ≤ 310
  · have lower : 24≤p := by
      by_contra! bad
      nlinarith [Nat.mul_self_le_mul_self (show p≤23 by omega), show 277≤M by omega]
    have hr : 29≤p := by
      by_contra! bad
      interval_cases p <;> norm_num at hp
    exact cert_box (a:=277) (by omega) h310 pi_310 (by decide : 0<29) hr (by decide)
  by_cases h358 : M ≤ 358
  · have lower : 25≤p := by
      by_contra! bad
      nlinarith [Nat.mul_self_le_mul_self (show p≤24 by omega), show 311≤M by omega]
    have hr : 29≤p := by
      by_contra! bad
      interval_cases p <;> norm_num at hp
    exact cert_box (a:=311) (by omega) h358 pi_358 (by decide : 0<29) hr (by decide)
  by_cases h430 : M ≤ 430
  · have lower : 27≤p := by
      by_contra! bad
      nlinarith [Nat.mul_self_le_mul_self (show p≤26 by omega), show 359≤M by omega]
    have hr : 29≤p := by
      by_contra! bad
      interval_cases p <;> norm_num at hp
    exact cert_box (a:=359) (by omega) h430 pi_430 (by decide : 0<29) hr (by decide)
  by_cases h522 : M ≤ 522
  · have lower : 30≤p := by
      by_contra! bad
      nlinarith [Nat.mul_self_le_mul_self (show p≤29 by omega), show 431≤M by omega]
    have hr : 31≤p := by
      by_contra! bad
      interval_cases p <;> norm_num at hp
    exact cert_box (a:=431) (by omega) h522 pi_522 (by decide : 0<31) hr (by decide)
  by_cases h660 : M ≤ 660
  · have lower : 33≤p := by
      by_contra! bad
      nlinarith [Nat.mul_self_le_mul_self (show p≤32 by omega), show 523≤M by omega]
    have hr : 37≤p := by
      by_contra! bad
      interval_cases p <;> norm_num at hp
    exact cert_box (a:=523) (by omega) h660 pi_660 (by decide : 0<37) hr (by decide)
  by_cases h846 : M ≤ 846
  · have lower : 37≤p := by
      by_contra! bad
      nlinarith [Nat.mul_self_le_mul_self (show p≤36 by omega), show 661≤M by omega]
    have hr : 37≤p := by
      by_contra! bad
      interval_cases p <;> norm_num at hp
    exact cert_box (a:=661) (by omega) h846 pi_846 (by decide : 0<37) hr (by decide)
  exact from_847 (by omega) hthin

theorem prime_count_201 : pi0 201 = 46 := by rw [tally_pi]; exact count202
end ResidueLayer
open Finset ResidueLayer
namespace FiniteDeficit

def pool : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,
  89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199]

private theorem pool_nodup : pool.Nodup := by decide +kernel

private theorem pool_full : pool.toFinset = P 201 := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [List.mem_toFinset,pool,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [P,U]
  · change pi0 201 ≤ _
    rw [prime_count_201,List.toFinset_card_of_nodup pool_nodup]
    decide

private theorem membership (k : ℕ) (hk : k ≤ 201) : k ∈ pool ↔ k.Prime := by
  rw [← List.mem_toFinset,pool_full]
  simp only [P,U,mem_filter,mem_Icc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.pos,hk⟩,h⟩⟩

def prefixPrimes (M : ℕ) := (pool.filter fun x ↦ x≤M).toFinset

theorem primes_match {M : ℕ} (hm : M ≤ 201) : P M = prefixPrimes M := by
  ext x
  simp only [P,U,mem_filter,mem_Icc,prefixPrimes,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_,hM⟩,hp⟩
    exact ⟨(membership x (by omega)).mpr hp,hM⟩
  · rintro ⟨hx,hM⟩
    have hp := (membership x (by omega)).mp hx
    exact ⟨⟨hp.pos,hM⟩,hp⟩

def tableD (M p : ℕ) : ℤ :=
  let primes := prefixPrimes M
  let C := primes.card
  let s := M%p
  let n := M-C
  let b := n%p
  let T : ℕ := ∑ x ∈ primes, if p ≤ x%p+s then 1 else 0
  let L := (((primes.erase 2).filter fun x ↦ p ∣ 2+x)).card
  ((C:ℤ)-s)^2+(b:ℤ)*(p-(b:ℤ))+2*p*(T:ℤ)-
    (p:ℤ)*((n:ℤ)-(M/p:ℕ)+2+(2*s+1-p:ℕ)+2*(L:ℤ))

theorem deficit_table {M : ℕ} (hM : M≤201) (p : ℕ) : deficit M p = tableD M p := by
  simp only [deficit,pi0,tail,carry,twos,O,primes_match hM,tableD]

def rowOK (M : ℕ) : Bool := pool.all fun p ↦
  if 2*p≤M ∧ 2*M<p^2 then decide (tableD M p ≤ -14) else true

theorem row_sound {M p : ℕ} (hm : M≤201) (hp : p.Prime) (h1 : 2*p≤M)
    (h2 : 2*M<p^2) (h : rowOK M = true) : deficit M p ≤ -14 := by
  have hmemp := (membership p (by omega)).mpr hp
  have hh := List.all_eq_true.mp h p hmemp
  simpa [h1,h2,←deficit_table hm] using hh

end FiniteDeficit
open Finset ResidueLayer
namespace FiniteDeficit

def listD (M p : ℕ) : ℤ :=
  let primes := pool.filter fun x ↦ x≤M
  let C := primes.length
  let s := M%p
  let n := M-C
  let b := n%p
  let T := primes.countP (fun x ↦ p ≤ x%p+s)
  let L := primes.countP (fun x ↦ x≠2 ∧ p ∣ 2+x)
  ((C:ℤ)-s)^2+(b:ℤ)*(p-(b:ℤ))+2*p*(T:ℤ)-
    (p:ℤ)*((n:ℤ)-(M/p:ℕ)+2+(2*s+1-p:ℕ)+2*(L:ℤ))

theorem table_list (M p : ℕ) : tableD M p = listD M p := by
  let l := pool.filter fun x ↦ x≤M
  have nd : l.Nodup := (show pool.Nodup by decide +kernel).filter _
  have hc := List.toFinset_card_of_nodup nd
  have et : (∑ x ∈ l.toFinset, if p ≤ x%p+M%p then 1 else 0) =
      l.countP (fun x ↦ p ≤ x%p+M%p) := by
    rw [← card_filter]
    exact nd.card_eq_countP
  have e : ((l.toFinset.erase 2).filter fun x ↦ p ∣ 2+x) =
      l.toFinset.filter (fun x ↦ x≠2 ∧ p ∣ 2+x) := by ext x; simp; tauto
  have el : ((l.toFinset.erase 2).filter fun x ↦ p ∣ 2+x).card =
      l.countP (fun x ↦ x≠2 ∧ p ∣ 2+x) := by rw [e]; exact nd.card_eq_countP
  dsimp only [tableD,listD,prefixPrimes]
  rw [hc,et,el]

def fastRow (M : ℕ) : Bool := pool.all fun p ↦
  if 2*p≤M ∧ 2*M<p^2 then decide (listD M p ≤ -14) else true

theorem fast_sound {M p : ℕ} (hm : M≤201) (hp : p.Prime) (h1 : 2*p≤M)
    (h2 : 2*M<p^2) (h : fastRow M = true) : deficit M p ≤ -14 := by
  apply row_sound hm hp h1 h2
  simpa only [fastRow,rowOK,table_list] using h

end FiniteDeficit
open FiniteDeficit ResidueLayer
namespace FiniteDeficit
private def window (a w : ℕ) : Bool := (List.range w).all (fun j ↦ fastRow (a+j))

private theorem from_window {a w M : ℕ} (h : window a w = true) (hl : a≤M) (hr : M<a+w) :
    fastRow M = true := by
  have member : M-a ∈ List.range w := List.mem_range.mpr (by omega)
  have e := List.all_eq_true.mp h (M-a) member
  simpa only [show a+(M-a)=M by omega] using e

set_option maxRecDepth 6000 in
private theorem window0 : window 0 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window8 : window 8 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window16 : window 16 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window24 : window 24 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window32 : window 32 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window40 : window 40 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window48 : window 48 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window56 : window 56 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window64 : window 64 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window72 : window 72 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window80 : window 80 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window88 : window 88 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window96 : window 96 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window104 : window 104 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window112 : window 112 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window120 : window 120 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window128 : window 128 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window136 : window 136 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window144 : window 144 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window152 : window 152 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window160 : window 160 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window168 : window 168 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window176 : window 176 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window184 : window 184 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window192 : window 192 8 = true := rfl
set_option maxRecDepth 6000 in
private theorem window200 : window 200 2 = true := rfl

private theorem all_rows (M : ℕ) (hb : M≤201) : fastRow M = true := by
  by_cases h0 : M<8
  · exact from_window window0 (by omega) h0
  by_cases h8 : M<16
  · exact from_window window8 (by omega) h8
  by_cases h16 : M<24
  · exact from_window window16 (by omega) h16
  by_cases h24 : M<32
  · exact from_window window24 (by omega) h24
  by_cases h32 : M<40
  · exact from_window window32 (by omega) h32
  by_cases h40 : M<48
  · exact from_window window40 (by omega) h40
  by_cases h48 : M<56
  · exact from_window window48 (by omega) h48
  by_cases h56 : M<64
  · exact from_window window56 (by omega) h56
  by_cases h64 : M<72
  · exact from_window window64 (by omega) h64
  by_cases h72 : M<80
  · exact from_window window72 (by omega) h72
  by_cases h80 : M<88
  · exact from_window window80 (by omega) h80
  by_cases h88 : M<96
  · exact from_window window88 (by omega) h88
  by_cases h96 : M<104
  · exact from_window window96 (by omega) h96
  by_cases h104 : M<112
  · exact from_window window104 (by omega) h104
  by_cases h112 : M<120
  · exact from_window window112 (by omega) h112
  by_cases h120 : M<128
  · exact from_window window120 (by omega) h120
  by_cases h128 : M<136
  · exact from_window window128 (by omega) h128
  by_cases h136 : M<144
  · exact from_window window136 (by omega) h136
  by_cases h144 : M<152
  · exact from_window window144 (by omega) h144
  by_cases h152 : M<160
  · exact from_window window152 (by omega) h152
  by_cases h160 : M<168
  · exact from_window window160 (by omega) h160
  by_cases h168 : M<176
  · exact from_window window168 (by omega) h168
  by_cases h176 : M<184
  · exact from_window window176 (by omega) h176
  by_cases h184 : M<192
  · exact from_window window184 (by omega) h184
  by_cases h192 : M<200
  · exact from_window window192 (by omega) h192
  exact from_window window200 (by omega) (by omega)

theorem bounded_deficit {M p : ℕ} (hm : M≤201) (hp : p.Prime)
    (ha : 2*p≤M) (hb : 2*M<p^2) : deficit M p ≤ -14 :=
  fast_sound hm hp ha hb (all_rows M hm)

theorem all_dense {M p : ℕ} (hp : p.Prime) (ha : 2*p≤M) (hb : 2*M<p^2)
    (dense : 29*M<40*(3*pi0 M+M/p)) : deficit M p ≤ -14 := by
  by_cases low : M≤201
  · exact bounded_deficit low hp ha hb
  · have := sparse_202 (show 202≤M by omega) hp hb
    omega

end FiniteDeficit
end A203527Dense

theorem OMA.solution : OMA.R_oeis_a203527_R1_H1_R2.H1 := by
  intro M p
  dsimp only
  intro _ hp _ ha hb _ dense
  have h := A203527Dense.FiniteDeficit.all_dense hp ha hb dense
  change A203527Dense.ResidueLayer.deficit M p ≤ 0
  omega

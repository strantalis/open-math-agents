import OMAReductions.R_Erdos1135_erdos_1135_R1

-- Credit: @strantalis. The affine lift and ordinary/shortcut bridge are from
-- @STARDUSTLC666's parent reduction. The parity-word formulation follows Terras
-- (Acta Arith. 30 (1976), 241-252). The relative return bound is proved below.
namespace OMA.R_Erdos1135_erdos_1135_R1_H1_R3
open CollatzConjecture Function
open OMA.R_Erdos1135_erdos_1135_R1 (residue_affine accelerated_iterate)

/-- Every eligible parity path eventually has a contracting coefficient.
The least contracting depth is specified on its canonical CRT representative. -/
def H1 : Prop :=
  let T := (fun v : ℕ => if v%2=0 then v/2 else (3*v+1)/2)
  ∀ n : ℕ, 1<n → n%27∈([1,4,7,10,16,19,25] : List ℕ) → n%256∈([27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255] : List ℕ) →
    ∃ k : ℕ, 8≤k ∧ (let r := n%(27*2^k)
      T^[k] (r+2^k) < T^[k] r + 2^k ∧
      ∀ j : ℕ, 8≤j → j<k → T^[j] r+2^j ≤ T^[j] (r+2^j))

/-- A finite, purely arithmetic test at each first contracting word. Only its
least representative in each modulo-27 class is tested. Positive overshoots
are allowed if every possible lifted overshoot is in the short descent region. -/
def H2 : Prop :=
  let T := (fun v : ℕ => if v%2=0 then v/2 else (3*v+1)/2)
  ∀ k r : ℕ, 8≤k → r<27*2^k → 1<r → r%27∈([1,4,7,10,16,19,25] : List ℕ) → r%256∈([27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255] : List ℕ) →
    T^[k] (r+2^k) < T^[k] r+2^k →
    (∀ j : ℕ, 8≤j → j<k → T^[j] r+2^j ≤ T^[j] (r+2^j)) →
    ∀ d : ℕ, r+d ≤ T^[k] r → (r+d)%27 = (T^[k] r)%27 →
      (r+d)%256 ∉ ([27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255] : List ℕ) ∧ 243*(r+d)+319 < 256*r

private theorem profile (T : ℕ → ℕ) (hT : T=(fun v : ℕ => if v%2=0 then v/2 else (3*v+1)/2)) :
    ∀ r : Fin 256, r.val ∉ ([27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255] : List ℕ) →
      ∃ j : Fin 9, 256*T^[j.val] r.val ≤ 243*r.val+319 ∧
        T^[j.val] (256+r.val) ≤ T^[j.val] r.val+243 := by
  subst T
  decide +kernel

private theorem visit (T : ℕ → ℕ) (hT : T=(fun v : ℕ => if v%2=0 then v/2 else (3*v+1)/2)) (y n : ℕ)
    (hy : y%256 ∉ ([27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255] : List ℕ)) (h : 243*y+319<256*n) :
    ∃ j, collatzStep^[j] y<n := by
  let r : Fin 256 := ⟨y%256,Nat.mod_lt _ (by decide)⟩
  let t := y/256
  obtain ⟨j,hb,hs⟩ := profile T hT r hy
  obtain ⟨a,ha⟩ := residue_affine T (by simp [hT]) j.val r.val
  let u := 2^(8-j.val)
  have hu : 2^j.val*u=256 := by
    dsimp [u]; rw [←pow_add, show j.val+(8-j.val)=8 by omega]; decide
  have H := ha u
  rw [hu] at H
  have hslope : a*u ≤ 243 := by omega
  have hyt : r.val+256*t=y := Nat.mod_add_div _ _
  have hy' : 2^j.val*(u*t)+r.val=y := by rw [←Nat.mul_assoc,hu]; omega
  have H' := ha (u*t)
  rw [hy',←Nat.mul_assoc] at H'
  have hs' := Nat.mul_le_mul_right t hslope
  obtain ⟨i,hi⟩ := accelerated_iterate T (by simp [hT]) y j.val
  refine ⟨i,?_⟩
  rw [hi,H']
  nlinarith only [hyt,hb,hs',h]

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R1.H1 := by
  intro first representatives n hn ha hs
  let T := (fun v : ℕ => if v%2=0 then v/2 else (3*v+1)/2)
  obtain ⟨k,h8,hfirst,hearlier⟩ := first n hn ha hs
  let M := 27*2^k
  let r := n%M
  let t := n/M
  have hM : 0<M := by dsimp [M]; positivity
  have hrep : r+M*t=n := Nat.mod_add_div _ _
  have h27 : 27 ∣ M := ⟨2^k,rfl⟩
  have h256 : 256 ∣ M := by
    refine ⟨27*2^(k-8),?_⟩
    have hc : 2^k=2^8*2^(k-8) := by rw [←pow_add]; congr 1; omega
    dsimp [M]; rw [hc]; ring
  have hra : r%27=n%27 := Nat.mod_mod_of_dvd n h27
  have hrs : r%256=n%256 := Nat.mod_mod_of_dvd n h256
  have hrs' : r%256∈([27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255] : List ℕ) := hrs ▸ hs
  have hr2 : 1<r := by
    by_contra! H
    have hl : r<256 := by omega
    rw [Nat.mod_eq_of_lt hl] at hrs'
    interval_cases r <;> simp at hrs'
  change T^[k] (r+2^k) < T^[k] r+2^k at hfirst
  have rep := representatives k r h8 (Nat.mod_lt _ hM) hr2 (hra ▸ ha) (hrs ▸ hs) hfirst hearlier
  obtain ⟨a,hlift⟩ := residue_affine T (fun _ => rfl) k r
  have hp := hlift 1
  simp only [Nat.mul_one, Nat.add_comm (2^k) r] at hp
  have hcontract : a < 2^k := by omega
  have hy := hlift (27*t)
  have hel : 2^k*(27*t)+r=n := by dsimp [M] at hrep; nlinarith only [hrep]
  rw [hel] at hy
  let y := T^[k] n
  have hyt : y=T^[k] r+27*a*t := by dsimp [y]; rw [hy]; ring
  obtain ⟨i,hi⟩ := accelerated_iterate T (fun _ => rfl) n k
  by_cases hbelow : y<n
  · exact ⟨i,hi ▸ hbelow⟩
  let d := y-n
  have hnd : n+d=y := by dsimp [d]; omega
  have hc : 27*a*t ≤ M*t := by
    exact Nat.mul_le_mul_right t (Nat.mul_le_mul_left 27 hcontract.le)
  have hd : r+d≤T^[k] r := by omega
  have hm : (r+d)%27=(T^[k] r)%27 := by
    have hn27 : n=r+27*(2^k*t) := by dsimp [M] at hrep; nlinarith only [hrep]
    have hy27 : y=T^[k] r+27*(a*t) := by rw [hyt]; ring
    omega
  obtain ⟨hclass, hsize⟩ := rep d hd hm
  have hshift : (r+d)%256=y%256 := by
    calc
      _ = (r%256+d)%256 := (Nat.mod_add_mod ..).symm
      _ = _ := by rw [hrs,Nat.mod_add_mod,hnd]
  have hle : r≤n := by omega
  obtain ⟨j,hj⟩ := visit T rfl y n (hshift ▸ hclass) (by omega)
  exact ⟨j+i,by rw [iterate_add_apply,hi]; exact hj⟩

end OMA.R_Erdos1135_erdos_1135_R1_H1_R3

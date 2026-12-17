import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Erdos364.Directions

variable {R K : Type*} [CommRing R] [Field K]

structure Flag (R : Type*) [CommRing R] where
  x : R
  y : R
  u : R
  v : R
  det : x*v-y*u = 1

variable {r : R} {ζ t : K}

/-- At t = 1 the primitive first row is (2,√3). -/
def base (hr : r^2 = 3) : Flag R :=
  ⟨2,r,r,2,by linear_combination -hr⟩

/-- The matrix implementing one turn has determinant 2+r. Its inverse
determinant 2-r rescales just the second row. -/
def turn (hr : r^2 = 3) (F : Flag R) : Flag R :=
  ⟨F.x+F.y,(r+1)*F.y-F.x,
   (2-r)*(F.u+F.v),(2-r)*((r+1)*F.v-F.u),by
     linear_combination -(F.x*F.v-F.y*F.u)*hr + F.det⟩

def flag (hr : r^2 = 3) : ℕ → Flag R
  | 0 => base hr
  | i+1 => turn hr (flag hr i)

def wedge (f : R →+* K) (r : R) (ζ t : K) (F : Flag R) :=
  (t+1)*f F.y - (ζ*t+(f r-ζ))*f F.x

theorem rotate (f : R →+* K) (hr : r^2 = 3) (hz : ζ^2 - f r*ζ + 1 = 0)
    (t : K) (F : Flag R) :
    wedge f r ζ (ζ*t) (turn hr F) = (ζ+1)*wedge f r ζ t F := by
  simp only [wedge,turn,map_add,map_mul,map_sub,map_one]
  linear_combination -(t*f F.y+f F.x)*hz

theorem fits (f : R →+* K) (hr : r^2 = 3) (hz : ζ^2 - f r*ζ + 1 = 0) (i : ℕ) :
    wedge f r ζ (ζ^i) (flag hr i) = 0 := by
  induction i with
  | zero => simp only [wedge,flag,base,pow_zero,show (2:R) = 1+1 by ring,map_add,map_one]; ring
  | succ i ih => rw [flag,pow_succ',rotate f hr hz,ih,mul_zero]

theorem primitive (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) {w : K} (hw : w^2 = 3) (hz : ζ^2-w*ζ+1 = 0) :
    IsPrimitiveRoot ζ 12 := by
  have h4 : ζ^4-ζ^2+1 = 0 := by
    linear_combination (ζ^2+w*ζ+1)*hz + ζ^2*hw
  have h6 : ζ^6 = -1 := by linear_combination (ζ^2+1)*h4
  have h12 : ζ^12 = 1 := by rw [show 12=6*2 by rfl,pow_mul,h6]; norm_num
  have hd := orderOf_dvd_of_pow_eq_one h12
  have hc : ∀ k : Fin 13, k.val ∣ 12 → k.val = 12 ∨ k.val ∣ 6 ∨ k.val ∣ 4 := by decide
  have hl : orderOf ζ ≤ 12 := Nat.le_of_dvd (by decide) hd
  rcases hc ⟨orderOf ζ,by omega⟩ hd with he|he|he
  · change orderOf ζ = 12 at he
    exact he ▸ IsPrimitiveRoot.orderOf ζ
  · have h := (IsPrimitiveRoot.orderOf ζ).pow_eq_one_iff_dvd 6 |>.mpr he
    rw [h6] at h
    exfalso; apply h2; linear_combination -h
  · have h := (IsPrimitiveRoot.orderOf ζ).pow_eq_one_iff_dvd 4 |>.mpr he
    have he2 : ζ^2 = 2 := by linear_combination h-h4
    rw [show 4=2*2 by rfl,pow_mul,he2] at h
    exfalso; apply h3; linear_combination h

theorem all_targets [CharZero K] (f : R →+* K) (hr : r^2 = 3)
    (hz : ζ^2 - f r*ζ + 1 = 0) (ht : t^12 = 1) :
    ∃ i < 12, wedge f r ζ t (flag hr i) = 0 := by
  have hw : (f r)^2 = 3 := by
    rw [← map_pow,hr,show (3:R) = 1+1+1 by ring,map_add,map_add,map_one]; ring
  obtain ⟨i,hi,rfl⟩ := (primitive (by norm_num) (by norm_num) hw hz).eq_pow_of_pow_eq_one ht
  exact ⟨i,hi,fits f hr hz i⟩

end Erdos364.Directions

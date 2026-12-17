import JSP300.Inactive
import Mathlib.NumberTheory.Zsqrtd.Basic

namespace Erdos364.Quadratic
open Directions IsUltrametricDist
noncomputable section

abbrev O := Zsqrtd 3
abbrev root : O := Zsqrtd.sqrtd

theorem sq_root : root^2 = 3 := by rw [sq,Zsqrtd.dmuld]; norm_num

variable {K : Type*} [Field K] {r : K}

def embed (hr : r^2 = 3) : O →+* K :=
  Zsqrtd.lift ⟨r, by rw [← sq,hr]; norm_num⟩

lemma embed_root (hr : r^2 = 3) : embed hr root = r := by
  change (↑(0:ℤ):K)+(↑(1:ℤ):K)*r = r
  simp

lemma embed_eq (hr : r^2 = 3) (x : O) :
    embed hr x = x.re+x.im*r := rfl

def basis (i : Fin 12) := flag sq_root i.val

section Local
variable {F L : Type*} [NormedField F] [IsUltrametricDist F] [NormedField L]
  [IsUltrametricDist L] {s : F}

theorem small (hr : s^2 = 3) (x : O) : ‖embed hr x‖ ≤ 1 := by
  have h3 : ‖(3:F)‖ ≤ 1 := by simpa using norm_natCast_le_one F 3
  have h : ‖s‖ ≤ 1 := by
    rw [← hr,norm_pow] at h3
    nlinarith
  rw [embed_eq]
  exact Jet.plus (norm_intCast_le_one F _)
    (Jet.mul_bound (norm_intCast_le_one F _) h)

theorem integral (hr : s^2 = 3) {J : Jet F L} (hg : J.Good s) (x : O) :
    J.Good (embed hr x) := by
  rw [embed_eq]
  exact Jet.Good.add (intCast_mem J.integral _) (Jet.Good.mul (intCast_mem J.integral _) hg)

variable [CharZero F] {ζ I z : F} {n p : ℕ}

/-- A local active witness with coefficients in the actual base order. -/
def Fit (L : Type*) [NormedField L] (hr : s^2 = 3) (z ζ : F) (n p : ℕ) (i : Fin 12) : Prop :=
  ∃ a b : F, z+1 = a*embed hr (basis i).x + b*embed hr (basis i).u ∧
    ζ*z+(s-ζ) = a*embed hr (basis i).y + b*embed hr (basis i).v ∧
    ‖a‖ = 1 ∧ ‖b/a‖ ≤ ‖(n:F)/6‖ ∧
    ∀ J : Jet F L, J.Good s → ‖J.D (b/a)‖*Jet.loss s p ≤ ‖(n:F)/6‖

theorem active (L : Type*) [NormedField L] [IsUltrametricDist L]
    (hr : s^2 = 3) (hz : ζ^2-s*ζ+1 = 0) (hi : I^2 = -1)
    (h : Triple n) (hp : p.Prime) (hsmall : ‖(p:F)‖ < 1)
    (hpn : p ∣ n) (he : z^12-1=2*I*n*z^6) :
    ∃ i : Fin 12, ‖z-ζ^i.val‖*‖(6:F)‖ ≤ ‖(n:F)‖ ∧ Fit L hr z ζ n p i := by
  obtain ⟨i,hidx,hnear,a,b,hx,hy,ha,hb,hd⟩ := Jet.active_estimate (L:=L)
    (embed hr) (small hr) sq_root (by rw [embed_root]; exact hz) hi h hp hsmall hpn he
  rw [embed_root] at hy hd
  exact ⟨⟨i,hidx⟩,hnear,a,b,hx,hy,ha,hb,fun J hg => hd J (integral hr hg)⟩

end Local
end
end Erdos364.Quadratic

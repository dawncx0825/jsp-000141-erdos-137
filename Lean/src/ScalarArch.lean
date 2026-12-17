import ScalarBalance

/- Coefficients of A_Γ on a fixed core partition. E lists unordered
pairs once with their nonnegative coefficients. The statement includes
the scalar source-minus-sink costs of all auxiliary exchange lines. -/
namespace Erdos137.Scalar
open Finset
noncomputable section

structure Arch (S E : Type) where
  l : E → S
  z : E → S
  same : E → Bool
  diag : S → ℝ
  κ : E → ℝ
  hk : ∀ e, 0 ≤ κ e
  t : S → ℝ
  a : S → ℝ
  ha : ∀ s, 0 ≤ a s

namespace Arch
variable {S E : Type} [Fintype S] [Fintype E] (G : Arch S E)

def traceForm :=
  (∑ s, G.diag s * G.t s ^ 2) - ∑ e, G.κ e * (G.t (G.l e) * G.t (G.z e))

def signedForm :=
  (∑ s, G.diag s * G.a s ^ 2) - ∑ e, G.κ e *
    (if G.same e then G.a (G.l e) * G.a (G.z e) else -(G.a (G.l e) * G.a (G.z e)))

def exchange (r w : ℕ) :=
  let n : ℝ := 2*(r:ℝ)*w
  (∑ s, G.diag s * auxNet true (n*G.t s) (G.a s) (n*G.t s) (G.a s) r w) -
  ∑ e, G.κ e * auxNet (G.same e) (n*G.t (G.l e)) (G.a (G.l e))
    (n*G.t (G.z e)) (G.a (G.z e)) r w

def error (r w : ℕ) := ∑ e, G.κ e * surcharge (G.same e) (G.a (G.l e)) (G.a (G.z e)) r w

def mass := ∑ e, G.κ e * (G.a (G.l e)*G.a (G.z e))

def target (n : ℕ) :=
  ((n:ℝ)+1)*n^2*G.traceForm + index n/2*G.signedForm

theorem exact_exchange (r w : ℕ) :
    G.exchange r w = index (2*(r*w))/2 * G.signedForm + G.error r w := by
  have hd (s : S) (t : ℝ) : auxNet true t (G.a s) t (G.a s) r w =
      index (2*(r*w))/2 * G.a s ^ 2 := by
    simpa [surcharge,sq] using balance true t (G.a s) t (G.a s) r w
  have he (e : E) (t u : ℝ) :
      auxNet (G.same e) t (G.a (G.l e)) u (G.a (G.z e)) r w =
      index (2*(r*w))/2 *
        (if G.same e then G.a (G.l e)*G.a (G.z e) else -(G.a (G.l e)*G.a (G.z e))) -
      surcharge (G.same e) (G.a (G.l e)) (G.a (G.z e)) r w :=
    eq_sub_of_add_eq (balance _ _ _ _ _ _ _)
  unfold exchange signedForm error
  simp only [hd,he,mul_sub,sum_sub_distrib]
  have hs {I : Type} [Fintype I] (u v : I → ℝ) (c : ℝ) :
      ∑ i, u i * (c * v i) = c * ∑ i, u i * v i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hs G.diag (fun s => G.a s ^ 2),
    hs G.κ (fun e => if G.same e then G.a (G.l e)*G.a (G.z e)
                    else -(G.a (G.l e)*G.a (G.z e)))]
  ring

omit [Fintype S] in
theorem error_bound (r w : ℕ) :
    4*(r:ℝ)^2 * G.error r w ≤ index (2*(r*w)) * G.mass := by
  rw [error,mass,mul_sum,mul_sum]
  apply sum_le_sum
  intro e _
  have h := mul_le_mul_of_nonneg_left
    (surcharge_bound (G.same e) _ _ (G.ha (G.l e)) (G.ha (G.z e)) r w) (G.hk e)
  linarith only [h]

/-- The starting constant lists plus all auxiliary sources minus sinks
are bounded by the target and an explicit mesh error. -/
theorem budget (r w : ℕ) (hr : 0 < r) :
    let n := 2*(r*w)
    ((n:ℝ)+1)*n^2*G.traceForm + G.exchange r w ≤
      G.target n + (G.mass/(4*(r:ℝ)^2))*index n := by
  intro n
  have h : G.error r w ≤ G.mass/(4*(r:ℝ)^2)*index n := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 4*(r:ℝ)^2)).mpr
    rw [mul_comm,mul_comm G.mass]
    exact G.error_bound r w
  rw [exact_exchange,target,← add_assoc]
  exact add_le_add_right h _

end Arch
end
end Erdos137.Scalar

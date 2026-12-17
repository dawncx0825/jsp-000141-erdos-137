import UpTensorJoinPlan
import ScalarFrameFeeFinal
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] {G n b : ℕ} {J : Sector}
namespace Plan
open Erdos137.Up.Calendar
variable {top ρ B H D : ℝ} (L : Plan K σ G n b top)
    (k : Λ → ℕ) (base : History G σ → ℝ)
    (a : History G σ) (r : Fin G) (z : σ)

structure Charges (k : Λ → ℕ) (base : History G σ → ℝ) (ρ : ℝ) : Prop where
  cop : ∀ r z l, legal (L.ds r z) (k l)
  bound : ∀ r a, Filled r.val a → ∀ z,
    L.budget a r z ≤ (ρ + base a - base (Function.update a r (some z))) * scale G n b L.ω

theorem charges_of_windows {R : ℝ}
    (ha : ∀ r z l, legal (L.ds r z) (k l))
    (hw : ∀ r a, Filled r.val a → ∀ z, Windows (L.tape a) (L.ds r z) G)
    (hl : ∀ r a, Filled r.val a → ∀ z, Limits (L.tape a) (L.ds r z) L.F G L.ω R)
    (hr : ∀ r a, Filled r.val a → ∀ z,
      eps G * R^8 ≤ ρ + base a - base (Function.update a r (some z))) :
    L.Charges k base ρ := by
  refine ⟨ha,fun r a h z => ?_⟩
  exact mixed_cost (L.tape a) (L.ds r z) L.F (hw r a h z) (hl r a h z) L.ht L.pos (hr r a h z)

variable [Profiles] [IsGalois ℚ K] [NeZero b] [NeZero n] (W : WindowPrice.System K)

set_option maxHeartbeats 2000000 in
theorem compare_price (hc : L.Charges k base ρ) (hf : Filled r.val a) (l : Λ)
    (M : Fin G → Factor K n) (d : (Fin G → Fin n) → ℝ) (hp : M r = 1) (hd : ∀ q, d q ≤ top) :
    let A := L.family k base a
    let A' := L.family k base (Function.update a r (some z))
    Calibration.measured (m:=fun _ : Fin G => n) M A.c A.Φ A.typed (A.T l) W A.ω (A.base l) d - ρ ≤
    Calibration.measured (m:=fun _ : Fin G => n) M A'.c A'.Φ A'.typed (A'.T l) W A'.ω (A'.base l) d := by
  have hs : 0 < scale G n b L.ω := by
    have hω := L.pos
    unfold scale
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos b)) (Nat.cast_pos.mpr Fintype.card_pos)) hω
  have h := L.payment k a r z W M d hf l (hc.cop r z l) hp hd
  have h' := div_le_div_of_nonneg_right
    (h.trans (add_le_add le_rfl (hc.bound r a hf z))) hs.le
  rw [add_div,mul_div_cancel_right₀ _ hs.ne'] at h'
  have hprice (u : History G σ) := price L.c L.hc (L.snapshot u) M d k top L.ω
    (fun l => base u + top * Packets.prefixRate K (k l)) W l
  refine (sub_le_sub (hprice a).le le_rfl).trans (le_trans ?_ (hprice (Function.update a r (some z))).ge)
  linarith only [h']

theorem compare_all (hc : L.Charges k base ρ) (ht : D + G*H ≤ top) :
    Comparison (L.family k base) W B H D ρ := by
  intro r x hx z l
  exact L.compare_price k base x.history r z W hc hx.used l x.mat (depth D x.step)
    (hx.fresh r le_rfl).1 (fun q => (hx.depth_le D q).trans ht)

theorem step_error (hc : L.Charges k base ρ) (hf : Filled r.val a) (l : Λ) (rate : ℝ)
    {t : ℝ} (ht : t ≤ top) :
    Packets.error W (L.family k base a) l rate t - ρ ≤
      Packets.error W (L.family k base (Function.update a r (some z))) l rate t := by
  rw [Packets.error_eq,Packets.error_eq,sub_right_comm]
  exact sub_le_sub (L.compare_price k base a r z W hc hf l (fun _ => 1) (fun _ => t) rfl
    (fun _ => ht)) le_rfl

end Plan
end
end Erdos137.Calibration.Edge.Joint
open Erdos137.Calibration.Edge.Joint
#print axioms Plan.charges_of_windows
#print axioms Plan.compare_all
#print axioms Plan.step_error

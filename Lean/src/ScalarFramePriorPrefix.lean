import ScalarFramePriorTransition
import ScalarFramePriorInitial
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Real Profile Shadow
variable {W : World L.series} {z : W.Val (fun _ => X)} {J : Sector}
  {x a : X → 𝓞 K} {D : Band} {t : ℝ}


variable {ι : Type} [Fintype ι] {y : X → ι → 𝓞 K}

theorem tray_zero (M : Test K A) (hy : A.Typed J y) (L : ScaledModel v κ) :
    (M + tray hy 0 0).read L = M.read L := by
  rw [Test.read_add]
  refine sup_eq_left.mpr (Read.le_iff.mpr fun W z hz => ?_)
  simp only [tray,Test.read_sum,World.sees_finset_sup,Test.read_tap,Tap.sees_read,
    hz.assigns,true_and,mem_univ,forall_true_left]
  intro j
  have ht : W.Typed J (fun i w => y (z i w) j) :=
    (hz.assigns.typed (.of_forall fun _ => hy)).map (fun _ f => f j)
  have hd := hz.assigns.zero.map (fun _ t => y t j)
  exact World.hasTapMod_of_at ht hd (by simpa using hd) (by simp)

theorem cost_zero [Profiles] (B : WindowPrice.System K) (M V : Test K A)
    (hy : A.Typed J y) : B.C.cost (M + tray hy 0 0 + V) = B.C.cost (M + V) := by
  refine B.C_transfer.eq (.cost _) (.cost _) fun L => ?_
  rw [← Asymptotic.const_inj (u:=L.U),L.const_testPrice,L.const_testPrice,
    Test.read_add,tray_zero,Test.read_add]

variable {Q R : Type} [Fintype Q] [Fintype R]
    {n : ℕ} {B : WindowPrice.System K} {δ ε : ℝ}
    {u w : Page K Q n J} {r : R → Query K (Q → Vec K n) J}
    {T : ℝ} {Z : Type} [Finite Z] [AddCommGroup Z] {m : ℕ} [NeZero m]

theorem Journey.prefix [Profiles] [IsGalois ℚ K] (lower : Lower K) (hj : Journey B r u w δ)
    (f : (Q → Vec K n) → Z) (φ : Z →+ (Q × Fin n → ModO K m))
    (hp : Function.Surjective φ) (he : ∀ z i, φ (f z) i = modO m (flat z i))
    (hT : 0 ≤ T) (hc : Coded f r T)
    (h₀ : J.mass*T*log (Nat.card Z) ≤ u.net B r + ε) :
    w.base + J.mass * (T * (Fintype.card Q*n*Module.finrank ℚ K * log m)) ≤
      B.C.cost (w.marker + tray (w.typed.post flat) m T) + ε + δ := by
  have h := hj.full lower f φ hp he hT hc h₀
  rw [zero_mul,zero_add,sub_zero,Page.calibration,cost_zero] at h
  linarith only [h]

end
end Erdos137.Scalar.Frame.Cold.Prior

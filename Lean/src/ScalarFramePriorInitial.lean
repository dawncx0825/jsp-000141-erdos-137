import ScalarFramePriorReduction
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Profile Real
open scoped Classical BigOperators
noncomputable section
variable {K Q R : Type} [Field K] [NumberField K] [Fintype Q] [Fintype R]
    {n : ℕ} {J : Sector} {B : WindowPrice.System K} {h δ ε : ℝ}

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {Z X : Type} [Finite X] [Nonempty X]
    {A : Env X}

def extendRead (P : Shadow.Stage K A) (W : Read L.series (fun _ => A)) :=
  W.comap (B:=fun _ => P.env) (fun _ => P.proj) ⊔ P.aux.read L

theorem clear_aux (P : Shadow.Stage K A) {S : Read L.series (fun _ => A)}
    (sat : Segre.Saturated L.series) (g : Reduction (extendRead P S)) :
    Asymptotic.const L.U (g.estimate - (P.base+P.err)) ≤ S.cost := by
  have h := (P.balance L zero_le_one S).2
  rw [one_mul,Test.scale_one] at h
  rw [map_sub,sub_le_iff_le_add]
  exact (g.reduced sat).trans h

variable [Profiles] [Bose] [Degree.SegreTheory]

def Initial (B : WindowPrice.System K) (S : Test K A) (a : ℝ) :=
  ∀ L : ScaledModel B.v₀ 0, ∃ (P : Shadow.Stage K A) (g : Reduction (extendRead P (S.read L))),
    a + (P.base+P.err) ≤ g.estimate

theorem Initial.bound {a : ℝ} {S : Test K A} (h : Initial B S a) : a ≤ B.C.cost S := by
  refine B.C_transfer'.le (.const _) (.cost _) ?_
  rintro ⟨L,hL⟩
  change a ≤ L.testPrice.cost S
  rw [← Asymptotic.const_le (u:=L.U),L.const_testPrice]
  obtain ⟨P,g,hg⟩ := h L
  exact (Asymptotic.const_le.mpr (le_sub_iff_add_le.mpr hg)).trans
    (clear_aux P (Segre.saturated B L hL) g)

variable [IsGalois ℚ K] [AddCommGroup Z] [Finite Z]
  {u w : Page K Q n J} {r : R → Query K (Q → Vec K n) J}
  {T d : ℝ} {m : ℕ} [NeZero m]

theorem Journey.initial_full (lower : Lower K) (hj : Journey B r u w δ)
    (f : (Q → Vec K n) → Z) (φ : Z →+ (Q × Fin n → ModO K m))
    (hp : Function.Surjective φ) (he : ∀ z i, φ (f z) i = modO m (flat z i))
    (hd : d ≤ T) (hc : Coded f r T)
    (red : Initial B (u.marker + outputs r u.typed) (u.base + J.mass*T*log (Nat.card Z) - ε)) :
    J.mass * (d * log (Nat.card Z) +
      (T-d) * (Fintype.card Q*n*Module.finrank ℚ K * log m)) ≤
      w.calibration B m d T + ε + δ := by
  refine hj.full lower f φ hp he hd hc ?_
  unfold Page.net
  linarith only [red.bound]

end
end Erdos137.Scalar.Frame.Cold.Prior
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Journey.initial_full
#check Erdos137.Scalar.Frame.Cold.Prior.Journey.initial_full
#check Erdos137.Scalar.Frame.Cold.Prior.Journey.level
#check Erdos137.Scalar.Frame.Cold.Prior.advance

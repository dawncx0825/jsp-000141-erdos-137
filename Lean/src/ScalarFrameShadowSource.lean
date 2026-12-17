import ScalarFrameShadowSignals

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open Erdos137.Up Calendar
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {N Z G : ℕ}
  (B : Signals I K N Z G)


namespace Source
variable {J : Type} [Fintype J] [Nonempty J]
    (f : Parts N Z → Sector) {ω : ℝ} (hw : ∀ l, (f l).mass = ω)
    (D : MarkIndex J I N Z → Type) [∀ q, Fintype (D q)] [∀ q, Nonempty (D q)]
    (φ : ∀ q, D q → Vec K (Calendar.batch G))

def env := Env.pi (fun q => Env.atom (f q.2.2) (D q))

def leaf (q : MarkIndex J I N Z) : Current K (env f D) (Calendar.batch G) ω where
  I _ := f q.2.2
  mass _ := hw _
  signal i z := φ q (z q) i
  typed i := fun _ _ h => congrArg (fun t => φ q t i) (h q le_rfl)

omit [Nonempty J] in
theorem average (q : MarkIndex J I N Z) (g : D q → ℝ) :
    (𝔼 y : ∀ j, D j, g (y q)) = 𝔼 z, g z := by
  refine (Fintype.expect_equiv (Equiv.piSplitAt q D) _ (fun y => g y.1) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ,expect_product]
  simp

def moment (q : MarkIndex J I N Z) :=
  𝔼 i, 𝔼 σ : K →+* ℂ, 𝔼 z, ‖σ (φ q z i : K)‖^2

omit [Nonempty J] in
theorem exact_moment (q : MarkIndex J I N Z) : (leaf f hw D φ q).square = moment D φ q := by
  dsimp only [Current.square,moment]
  refine expect_congr rfl fun i _ => expect_congr rfl fun σ _ => ?_
  rw [Subsingleton.elim (Fintype.ofFinite (∀ j, D j)) (inferInstance : Fintype (∀ j, D j))]
  exact average D q (fun z => ‖σ (φ q z i : K)‖^2)

def seed {κ : ℝ} (hk : 0 < κ) (hp : 0 < ω) (H : ℝ)
    (Y : J → I → Parts N Z → ℝ) (hy : ∀ j i l, 0 ≤ Y j i l)
    (hm : ∀ q, moment D φ q ≤ (Y q.1 q.2.1 q.2.2)^2)
    (W : J → ℝ) (old : J → Parts N Z → ℝ) : Signals I K N Z G where
  S := ∀ q, D q
  env := env f D
  J := J
  κ := κ
  hk := hk
  ω₀ := ω
  pos := hp
  ω _ := ω
  dev _ := by simpa using mul_nonneg (eps_pos G).le hp.le
  C := leaf f hw D φ
  H := H
  Y := Y
  nonneg := hy
  rms q := (exact_moment f hw D φ q).le.trans (hm q)
  W := W
  old := old
end Source

end
end Erdos137.Scalar.Frame.Cold.Shadow

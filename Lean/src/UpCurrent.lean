import UpBulk
import UpEdgeCost
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Erdos137.Up
open OAI.NumberTheory.Beal Cone WindowPrice NumberField Filter Finset Real
open Erdos137.Relative.Joint Erdos137.Price
open scoped Classical BigOperators Topology RealInnerProductSpace NNRat
noncomputable section

theorem centered_le {X : Type} [Fintype X] [Nonempty X] (f : X → ℂ) :
    (𝔼 x, ‖f x - (𝔼 y, f y)‖^2) ≤ (𝔼 x, ‖f x‖^2) := by
  let μ := 𝔼 y, f y
  have he : (𝔼 x, inner ℝ (f x) μ) = ‖μ‖^2 := by
    change (𝔼 x, (((innerₗ ℂ).flip μ).restrictScalars ℚ≥0) (f x)) = _
    rw [← map_expect]
    exact real_inner_self_eq_norm_sq μ
  change (𝔼 x, ‖f x - μ‖^2) ≤ _
  simp only [norm_sub_sq_real,expect_add_distrib,expect_sub_distrib,← mul_expect,
    expect_const univ_nonempty,he]
  linarith [sq_nonneg ‖μ‖]

structure Current (E : Type) [Field E] [NumberField E] {X : Type} (A : Env X)
    (b : ℕ) (ω : ℝ) where
  I : Fin b → Sector
  mass : ∀ i, (I i).mass = ω
  signal : Fin b → X → 𝓞 E
  typed : ∀ i, A.Typed (I i) (signal i)

namespace Current
variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}
  {b : ℕ} {ω : ℝ} (C : Current E A b ω) (hb : 0 < b)
  (J : Pieces E) (H : ℝ) {Y : ℝ} (hy : 0 ≤ Y)

def batch (hb : 0 < b) (hy : 0 ≤ Y) : Batch E A :=
  ⟨J,b,hb,C.I,ω,C.mass,C.signal,C.typed,fun _ _ => H,Y,hy⟩

variable [Finite X] [Nonempty X]

def square :=
  letI := Fintype.ofFinite X
  𝔼 i, 𝔼 σ : E →+* ℂ, 𝔼 x, ‖σ (C.signal i x : E)‖^2

theorem admissible (h : C.square ≤ Y^2) : (C.batch J H hb hy).Admissible := by
  let _ := Fintype.ofFinite X
  apply le_trans _ h
  exact expect_le_expect fun i _ => expect_le_expect fun σ _ =>
    centered_le (fun x => σ (C.signal i x : E))

end Current
end
end Erdos137.Up
#print axioms Erdos137.Up.centered_le
#print axioms Erdos137.Up.Current.admissible

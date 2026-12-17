import UpChebInputs
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {E I J Z Y : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Fintype Z]
  [Finite Y] [Nonempty Y] {A : Env Y} {n : ℕ}


attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
namespace Board
variable {R : Reading E} (B : Board I J Z E R.env n)
  {v : FinPlace E} {a : ℝ} {L : ScaledModel v R.κ}
  {W : World L.series} {x : W.Val (fun _ => R.X)}
  (M : I → Coordinates n J → 𝓞 E) (o : Option J → ℕ) (D : Z → ℝ)

variable {t : ℝ} (m : Mesh t) (q : Gal(E/ℚ) → ↥m.s → I → ℕ)

def marked (v : FinPlace E) (a : ℝ) : Prop :=
  ∀ L : ScaledModel v R.κ, [L.WindowLaws] →
    ∀ (W : World L.series) (x : W.Val (fun _ => R.X)), W.Sees ((R.neutral.scale a).read L) x →
    ∀ k g l i, 0 < q g l i → ∀ u, 0 ≤ u → u ≤ a * D k →
    Cold.Emits L W g⁻¹ (B.c k).J ((m.band l).scale R.κ R.κ_pos) (q g l i) u
      (evalAt (B.Φ k) x (Pi.single (.inl i) 1))

def fixed (v : FinPlace E) (a : ℝ) : Prop :=
  ∀ L : ScaledModel v R.κ, [L.WindowLaws] →
    ∀ (W : World L.series) (x : W.Val (fun _ => R.X)), W.Sees ((R.neutral.scale a).read L) x →
      B.differences M D a x

theorem deliver (hs : B.spaced o D) (hc : B.captures v a) (ha : 0 ≤ a)
    (hd : B.fixed M D v a) (hm : B.marked D m q v a)
    (hx : W.Sees ((R.neutral.scale a).read L) x) [L.WindowLaws] (k : Z)
    (g : Gal(E/ℚ)) (l : ↥m.s) (b : Option J) :
    SignalsAt M (o ∘ part) (q g l) (evalAt (B.Φ k) x) (B.c k)
      ⟨g⁻¹,(m.band l).scale R.κ R.κ_pos⟩ (a*(B.top k b+1)) (o b) := by
  have h₁ := mul_le_mul_of_nonneg_left (hs.1 k b) ha
  have h₂ := mul_nonneg ha (add_nonneg (B.pos k b) zero_le_one)
  have hh := hd L W x hx
  refine ⟨?_,fun i => (hh k i).mono h₁,B.earlier M o D hs hc hx ha k b⟩
  intro i hi
  have he := B.input_zero M o D hs hc hx ha hh k i
  exact ⟨hm L W x hx k g l i hi _ h₂ h₁,he.typed,he.floor⟩

theorem stage {N : ℕ} (B : Board I J Z E R.env (2*N))
    (M : I → Coordinates (2*N) J → 𝓞 E)
    (hs : B.spaced o D) (hc : B.captures v a) (ha : 0 ≤ a)
    (hd : B.fixed M D v a) (hm : B.marked D m q v a) :
    staged (R:=R) m N M o q B.bundle B.Φ v a := by
  constructor
  · intro k g l L _ W x hx
    exact B.deliver M o D m q hs hc ha hd hm hx k g l none
  · intro k j g l L _ W x hx
    exact B.deliver M o D m q hs hc ha hd hm hx k g l (some j)

end Board
end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.Board.deliver
#print axioms Erdos137.Taps.Panel.Board.stage

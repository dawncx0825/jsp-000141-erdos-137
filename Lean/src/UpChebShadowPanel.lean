import ScalarFrameShadowMix
import ScalarFrameShadowMake
import UpChebMarked

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open Erdos137.Up Calendar
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {N Z G : ℕ}
  (B : Signals I K N Z G)

attribute [local instance] Erdos137.Relative.Reading.finite Erdos137.Relative.Reading.nonempty
open Erdos137.Price Erdos137.Relative.Joint

variable {e : ℝ} {H : B.J × I → ℝ} {f : Parts N Z → Sector}
    {J : Sector} (F : Group B e H f J) (V : Stage K F.work.env) (hV : V.Flat)





variable [IsGalois ℚ K] [IsTotallyComplex K]
  {M : ℕ} [NeZero M] {ζ : K} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (Y U : I → Actual K) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t N Z (Y i) (fee i)) (A : Arrangement hζ Y U fee D)
  (cmd : Signals.Commands (loaded B F V hV))



open Erdos137.Taps Erdos137.Taps.Panel
variable [DecidableEq I] {Z₀ : Type} [Fintype Z₀] {n : ℕ}
  (P : Board (GraphIndex I (Coordinates n I)) I Z₀ K (loaded B F V hV).env n)
  (d : Z₀ → ℝ)
  (p : Z₀ → I → B.J × Fin (Calendar.batch G) → 𝓞 K)

set_option Elab.async false in
theorem board_marked (hf : fixed B f)
    (haux : ∃ R : Test K (loaded B F V hV).env, cmd.rest = auxiliary B F V hV + R)
    (hc : ∀ k, (P.c k).J = J)
    (hΦ : ∀ k i, P.Φ k (Pi.single (.inl (.inl i)) 1) = mix B F V i (p k i))
    (hp : ∀ k i j, p k i j ≠ 0 → d k ≤ H (j.1,i))
    (hh : high (loaded B F V hV) d e) (v : FinPlace K) (α : ℝ) (ha : 0 ≤ α) :
    Board.marked (R:=(loaded B F V hV).read hζ Y U fee D A cmd) P d A.m
      (readingOrder (n:=n) hζ Y U fee D A) v α := by
  intro L hL W x hx k g l i hi u _ hu
  let L₀ : ScaledModel v B.κ := L
  let _ : L₀.WindowLaws := hL
  rcases i with i|i
  · rw [hc k]
    have he : evalAt (P.Φ k) (W:=W) x (Pi.single (.inl (.inl i)) 1) =
        (fun t w => mix B F V i (p k i) (x t w)) := by
      funext t w
      exact congrFun (hΦ k i) _
    erw [he]
    refine mix_emits B F V hV hζ Y U fee D A cmd (L:=L₀) (W:=W) hf haux x hx g l i (p k i)
      (u:=u) (fun j hj => hu.trans (mul_le_mul_of_nonneg_left (hp k i j hj) ha)) hh.1 ?_
    intro r m hm
    have h₁ := hh.2 r m hm
    refine ⟨h₁.1,?_⟩
    calc
      levelTop u m ≤ levelTop (α*d k) m := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = α * levelTop (d k) m := by unfold levelTop;ring
      _ ≤ α*B.H := mul_le_mul_of_nonneg_left (h₁.2 k) ha
  exact False.elim ((Nat.lt_irrefl 0) hi)

end
end Erdos137.Scalar.Frame.Cold.Shadow
#print axioms Erdos137.Scalar.Frame.Cold.Shadow.board_marked
#check Erdos137.Scalar.Frame.Cold.Shadow.board_marked

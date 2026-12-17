import UpChebCommandSupply
import UpTapBranchLow
import UpChebExecution
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {E I J Z F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Fintype Z]
  {X Y G n M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : J → Actual E) (fee : J → ℝ)
  (D : ∀ i, LeafData hζ t X Y (V i) (fee i))
  (A : Arrangement hζ V U fee D)
  (S : Signals J E X Y G)

  (cmd : S.Commands)
  (B : Board (GraphIndex J (Coordinates n J)) J Z E S.env n)
  (d : Z → ℝ) (e : ℝ)

open Erdos137.Scalar.Frame.Cold

def readingOrder (g : Gal(E/ℚ)) (l : ↥A.m.s) :=
  graphOrder (N:=Coordinates n J) (fun i => A.orders i g l)

def high : Prop :=
  e < 1 ∧ ∀ l : Parts X Y, ∀ b : ℕ, portion l = 1/(2:ℝ)^b →
    (Calendar.pad G).z ≤ (1-e)^b ∧ ∀ k, levelTop (d k) b ≤ S.H

def branches (v : FinPlace E) (a : ℝ) : Prop :=
  ∀ L : ScaledModel v S.κ, [L.WindowLaws] →
    ∀ (W : World L.series) (x : W.Val (fun _ => S.S)),
      W.Sees (((S.read hζ V U fee D A cmd).neutral.scale a).read L) x →
    ∀ k i, ∃ j, PacketBranch S (W:=W) x j i e (a*d k) (B.c k).J
      (evalAt (B.Φ k) x (Pi.single (.inl (.inl i)) 1))

theorem mark_of_branches (v : FinPlace E) (a : ℝ) (ha : 0 ≤ a)
    (hh : high S d e) (hb : branches hζ V U fee D A S cmd B d e v a) :
    Board.marked (R:=S.read hζ V U fee D A cmd) B d A.m
      (readingOrder (n:=n) hζ V U fee D A) v a := by
  intro L hL W x hx k g l i hi u _ hu
  let L₀ : ScaledModel v S.κ := L
  letI : L₀.WindowLaws := hL
  rcases i with i|i
  · obtain ⟨j,hj⟩ := hb L₀ W x hx k i
    refine packet_marker hζ V U fee D A S cmd (L:=L₀) (W:=W) x hx j i g l
      (h:=u) hh.1 ?_ (branch_lower hj hu)
    intro r b hq
    have hp := hh.2 r b hq
    refine ⟨hp.1,?_⟩
    calc
      levelTop u b ≤ levelTop (a*d k) b := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = a * levelTop (d k) b := by unfold levelTop; ring
      _ ≤ a * S.H := mul_le_mul_of_nonneg_left (hp.2 k) ha
  · exact False.elim ((Nat.lt_irrefl 0) hi)

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.mark_of_branches

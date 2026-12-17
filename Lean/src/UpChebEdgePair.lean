import UpChebEdgeForward
import UpPolarJointLoss
import UpPolarRounded
import UpTensorSplitLane

namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section
variable {K X Y Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {A : Env X} {B : Env Y} {p : Fin G} {t : Fin (n+n)}
local notation "wd" => (fun _ : Fin G => n+n)
local notation "Rows" => OtherWords (m:=fun _ : Fin G => n+n) p t

theorem legal_dual {H J : ℝ} (L Q : Factor K n) (h : Fin n → ℝ)
    (hJ : 1 ≤ J) (hH : 0 ≤ H) (hh : h ∈ orderedBox n H)
    (hm : ∀ (τ : K →+* ℂ) i j, ‖τ ((Q*L) i j:K)‖ ≤ J) :
    Legal J H (dual Q L) (opposite h H) := by
  refine ⟨dual_unit _ _,?_,opposite_order hh hH⟩
  intro i τ j
  obtain ⟨i,rfl⟩ := (dualOrder n).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective j
  rcases i with i|i <;> rcases j with j|j
  · simpa [dual,Reverse.complete] using hm τ.toRingHom i j
  · simpa [dual,Reverse.complete] using (legal_one (K:=K) (n:=n) hJ hH).small i τ j
  · simpa [dual,Reverse.complete] using (legal_one (K:=K) (n:=n) hJ hH).small i τ j
  · simpa [dual,Reverse.complete] using zero_le_one.trans hJ

/-- A single pair of input maps suffices for the forward and reverse tests.
Changing the current matrix never changes these maps. -/
structure Split (K Λ : Type) [Field K] [NumberField K] {X Y : Type}
    (A : Env X) (B : Env Y) (b : ℕ) {G n : ℕ} (p : Fin G) (t : Fin (n+n)) where
  c : Fin b → Cut
  f : Fin b → (OtherWords (m:=fun _ : Fin G => n+n) p t × Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K)
  g : Fin b → (OtherWords (m:=fun _ : Fin G => n+n) p t × Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K)
  left : ∀ u a, A.Typed (c u).J (f u a)
  right : ∀ u a, B.Typed (c u).J (g u a)
  S : Λ → Test K A
  T : Λ → Test K B
  ω : ℝ
  base : Λ → ℝ

namespace Split
variable (F : Split K Λ A B b p t)

def packets : Packets K Λ G (n+n) b where
  Y := X × Y
  A := A.prod B
  c := F.c
  Φ := fun u => splice (twinIndex p t) (F.f u) (F.g u)
  typed := fun u j => splice_typed (twinIndex p t) _ _
    (fun _ => F.left u _) (fun _ => F.right u _) j
  T := fun l => pairedTest (F.S l) (F.T l)
  ω := F.ω
  base := F.base

variable (x : State K σ G (n+n)) (D : ℝ) (L Q : Factor K n) (r : ℕ → ℝ)

def program : RowProgram K A B n (Fin b × Rows) where
  c := fun a => F.c a.1
  d := fun a => laneBase (m:=wd) p t D x.step a.2
  r := r
  M := L
  Q := Q
  Φ := fun a => (F.f a.1).comp (halfCoeffs p t x.mat a.2)
  Ψ := fun a => (F.g a.1).comp (halfCoeffs p t x.mat a.2)
  active := fun _ _ => F.left _ _
  spare := fun _ _ => F.right _ _

theorem joint (M : Fin G → Factor K (n+n)) (he : ∀ q, q ≠ p → M q = x.mat q)
    (u : Fin b) (v : Rows) :
    primingForm (m:=wd) p t M (F.packets.Φ u) v = (F.program x D L Q r).jointMap (u,v) := by
  rw [lane_unchanged (m:=wd) p t M x.mat he]
  exact LinearMap.ext fun a => priming_splice p t x.mat (F.f u) (F.g u) v a

end Split
end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.legal_dual
#print axioms Erdos137.Calibration.Edge.Split.joint

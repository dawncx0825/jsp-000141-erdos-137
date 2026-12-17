import GeomArmMix

/- A criterion involving marked blocks only. Separation is deduced
   from the polynomial support of the covariance entries. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators Topology
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  {G : Joint.Plan E A} [Fintype D] [DecidableEq D] {P : Mux E A Unit D 1}
  {g : Factor} {n b : ℕ} {κ C M δ T u : ℝ} {hk : 0 < κ}
  {v : InfinitePlace E} [Fintype X] [Nonempty X]
  {h : Prepared G P g hk C v n T u M}
  {Y : ∀ p, ¬ ordinaryPath G p →
    (routing G P g n).Arm T b (load G P g hk C v n T u b) (M/b) p}
  (L : (routing G P g n).Coupling (combine h Y))

attribute [local instance] seedFinite signalFinite noiseFinite


def piece {G : Joint.Plan E A} (D : Type) [Fintype D] [DecidableEq D]
    (Z : Paths G D n → Paths G D n → ℂ) (m : Mark G) :=
  sectionZ (partition G D n) Z (.inr m)

def payout (Z : Paths G D n → Paths G D n → ℂ)
    (W : ((G.mux P).grid g n).Assign b → Paths G D n → ℂ)
    (hc : ∀ m : Mark G, Strict (piece D Z m)) (m : Mark G) :=
  (𝔼 x, Q (piece D Z m) (hc m)
    (Hermite.restrict (partition G D n) (W x) (.inr m))) / 2

abbrev rig := (routing G P g n).wire (combine h Y) L

structure Local (δ : ℝ) where
  fixed : ∀ s i, L.c (path G s) i = 0
  diag : ∀ s, L.cov (path G s) (path G s) = 0
  off : ∀ p t, colour G p ≠ colour G t → L.cov p t = 0
  slack : ℝ
  cost : ∀ (σ : AlgebraicClosure E →+* ℂ), σ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding →
    ∀ (z : (routing G P g n).Vars b → ℂ), OnTorus G P g C z κ M (rad G P g hk C v n) →
      ∃ (hc : ∀ m : Mark G, Strict (piece D (cov G P g C (rig L) σ z) m)) (a : ℝ),
        ‖MvPolynomial.eval₂Hom σ z (rig L).model.φ‖ ≤ exp a ∧ 0 ≤ a + slack ∧
        (∑ m, payout (P := P) (g := g) (b := b)
          (cov G P g C (rig L) σ z) (response G P g C (rig L) σ z) hc m) + a ≤
          (∑ m, markerDue G P g hk v n m) + δ

namespace Local
variable {L} (q : Local L δ)

include q in
omit [Nonempty X] in
theorem separated (σ : AlgebraicClosure E →+* ℂ) (z : (routing G P g n).Vars b → ℂ)
    (hc : ∀ m : Mark G, Strict (piece D (cov G P g C (rig L) σ z) m)) :
    Separated (partition G D n) (cov G P g C (rig L) σ z) where
  off j k hj i a := by
    have he : colour G (partition G D n ⟨j,i⟩) ≠ colour G (partition G D n ⟨k,a⟩) := by
      rw [show colour G (partition G D n ⟨j,i⟩) = j from colour_project G j i,
        show colour G (partition G D n ⟨k,a⟩) = k from colour_project G k a]
      exact hj
    simp only [cov,scaled,Outlet.model,rig,Routing.wire,q.off _ _ he,warp,map_zero,mul_zero]
  local_strict j := by
    cases j with
    | inr m => exact hc m
    | inl s =>
      have he : sectionZ (partition G D n) (cov G P g C (rig L) σ z) (.inl s) =
          fun _ _ => 0 := by
        funext i k
        change cov G P g C (rig L) σ z (path G s) (path G s) = 0
        simp only [cov,scaled,Outlet.model,rig,Routing.wire,q.diag,warp,map_zero,mul_zero]
      rw [he]
      exact strict_zero

def form (hM : 0 ≤ M) : Form G P g hk C v n b T u M δ where
  O := rig L
  safe := Routing.wire_safe _ _ _ (div_nonneg hM (Nat.cast_nonneg b))
  first := original h Y L
  fixed := q.fixed
  mean := affine h Y L
  diag := q.diag
  slack := q.slack
  marked σ hσ z hz := by
    obtain ⟨hc,a,ha,hs,hw⟩ := q.cost σ hσ z hz
    exact ⟨q.separated σ z hc,a,ha,hs,hw⟩

end Local
end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.Local.form

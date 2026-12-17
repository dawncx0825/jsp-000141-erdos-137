import GeomTorusBill

/- Build the actual Hermite site from a marked covariance experiment.
   The ordinary rows use their unmodified cold polynomials. The
   centering correction occurs only at the archimedean outlet. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators Topology
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} {κ M ε T u : ℝ} {b : ℕ}
  (hk : 0 < κ) (C : ℝ) (v : InfinitePlace E) [Fintype X] [Nonempty X]

attribute [local instance] seedFinite signalFinite noiseFinite

def cov (O : (routing G P g n).Terminal T b) (σ : AlgebraicClosure E →+* ℂ)
    (z : (routing G P g n).Vars b → ℂ) :=
  scaled C (fun i j => MvPolynomial.eval₂Hom σ z (O.model.Z i j))

def response (O : (routing G P g n).Terminal T b) (σ : AlgebraicClosure E →+* ℂ)
    (z : (routing G P g n).Vars b → ℂ) (x : ((G.mux P).grid g n).Assign b) :=
  linear C (fun i => MvPolynomial.eval₂Hom σ z (O.model.y x i))

def Good (n : ℕ) (M ε : ℝ) :=
  ∀ (b : ℕ) (T : ℝ) (z : (routing G P g n).Vars b → ℂ),
      OnTorus G P g C z κ M (rad G P g hk C v n) →
      ∀ (σ : AlgebraicClosure E →+* ℂ), σ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding →
      ∀ (Z : Paths G D n → Paths G D n → ℂ) (hs : Separated (partition G D n) Z)
        (W : ((G.mux P).grid g n).Assign b → Paths G D n → ℂ) (L : ℝ),
        (∀ s, Z (path G s) (path G s) = 0) →
        (∀ x s, W x (path G s) = output G P g s C z σ T x) →
        (∑ m, blockCost G hs W m) + L ≤ (∑ m, markerDue G P g hk v n m) + ε →
        (𝔼 x, Q Z hs.strict (W x)/2) + L ≤
          (Calibrated.ledger G P hk g n).norm (G.mux P) g (tail G P) v + 2*ε

theorem late_good (n : ℕ) (he : 0 < ε) : ∀ᶠ M in atTop, Good G P g hk C v n M ε :=
  torus_bill G P g hk C v n he

structure Form (n b : ℕ) (T u M ε : ℝ) where
  O : (routing G P g n).Terminal T b
  safe : O.SafeProbe ((routing G P g n).weights
    (adjust G P g C (rad G P g hk C v n)) κ T C u b) (M/b)
  first : ∀ x s, O.V (path G s) * O.z x (path G s) =
    (routing G P g n).ordinary T b (path G s) x
  fixed : ∀ s i, O.c (path G s) i = 0
  mean : ∀ s, O.r (path G s) = (routing G P g n).subtract b (path G s)
  diag : ∀ s, O.cov (path G s) (path G s) = 0
  slack : ℝ
  marked : ∀ (σ : AlgebraicClosure E →+* ℂ), σ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding →
    ∀ (z : (routing G P g n).Vars b → ℂ), OnTorus G P g C z κ M (rad G P g hk C v n) →
      ∃ (hs : Separated (partition G D n) (cov G P g C O σ z)) (L : ℝ),
        ‖MvPolynomial.eval₂Hom σ z O.model.φ‖ ≤ exp L ∧ 0 ≤ L + slack ∧
        (∑ m, blockCost G hs (response G P g C O σ z) m) + L ≤
          (∑ m, markerDue G P g hk v n m) + ε

namespace Form
variable {G P g hk C v}
  (F : Form G P g hk C v n b T u M ε)

omit [Nonempty X] in
theorem fix_value (σ : AlgebraicClosure E →+* ℂ)
    (z : (routing G P g n).Vars b → ℂ) (x : ((G.mux P).grid g n).Assign b) (s : Strand G D n) :
    response G P g C F.O σ z x (path G s) = output G P g s C z σ T x := by
  simp only [response,linear,Outlet.model,F.first,F.mean,Outlet.cross,F.fixed,map_zero,
    zero_mul,warp,sum_const_zero,add_zero,mul_zero,output]

omit [Nonempty X] in
theorem diag_zero (σ : AlgebraicClosure E →+* ℂ)
    (z : (routing G P g n).Vars b → ℂ) (s : Strand G D n) :
    cov G P g C F.O σ z (path G s) (path G s) = 0 := by
  simp only [cov,scaled,Outlet.model,F.diag,warp,map_zero,mul_zero]

set_option maxHeartbeats 1100000 in
def site (hu : 0 < u) (hb : 0 < b) (h : Good G P g hk C v n M ε) :
    letI : Fintype (((G.mux P).grid g n).Assign b) := Fintype.ofFinite _
    F.O.Analysis (algebraMap E (AlgebraicClosure E))
      ((routing G P g n).weights (adjust G P g C (rad G P g hk C v n)) κ T C u b)
      (M/b) ((routing G P g n).w T b) C u (κ/b) (κ/u) b v := by
  letI : Fintype (((G.mux P).grid g n).Assign b) := Fintype.ofFinite _
  refine ⟨F.safe,(routing G P g n).torus (adjust G P g C (rad G P g hk C v n)) κ M C b,
    Routing.shift_eq _ _ _ _ _ _ _ _ hk hu hb,fun _ _ => rfl,
    (Calibrated.ledger G P hk g n).norm (G.mux P) g (tail G P) v + 2*ε,F.slack,?_⟩
  intro σ hσ z hz
  obtain ⟨hs,L,hL,hZ,hc⟩ := F.marked σ hσ z hz
  refine ⟨hs.strict,L,hL,hZ,le_trans (le_of_eq ?_)
    (h b T z hz σ hσ _ hs _ L (F.diag_zero σ z) (F.fix_value σ z) hc)⟩
  refine congrArg (fun a : ℝ => a + L) (expect_congr ?_ (fun _ _ => rfl))
  ext
  simp

end Form
end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.Form.site

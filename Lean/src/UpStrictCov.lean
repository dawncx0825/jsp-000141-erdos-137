import GeomSweepFeed
import GeomNodeApprox

noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField Clock
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)
open MvPolynomial
variable [Nonempty X]

theorem cov_approx (n : ℕ) [IsTotallyComplex E] {r : E} (hr : r^2 = 3)
    {t : ℝ} (ht : 0 < t) :
    ∃ Z : Selected (pin G D m) n → Selected (pin G D m) n → MvPolynomial (Act G m D n) (𝓞 E),
      (∀ i j, Z i j = Z j i) ∧ ∀ a : disk G P g m hk v n, ∀ i j,
      ‖eval₂Hom (v.embedding.comp (algebraMap (𝓞 E) E)) a.val (Z i j) -
        (fixed G P g m hk v a 0).Z i j‖ < t := by
  have h (i j : Selected (pin G D m) n) : ∃ Q : MvPolynomial (Act G m D n) (𝓞 E),
      ∀ a : disk G P g m hk v n,
      ‖eval₂Hom (v.embedding.comp (algebraMap (𝓞 E) E)) a.val Q -
        (fixed G P g m hk v a 0).Z i j‖ < t := by
    obtain ⟨p,hp⟩ := fixed_series G P g m hk v 0 i j _ (half_pos ht)
    obtain ⟨q,_,hq⟩ := approximate_poly _ (global_dense hr v.embedding)
      (panel G P g m hk v n) (fun _ => (Real.exp_pos _).le) p (half_pos ht)
    refine ⟨q,fun a => ?_⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ (eval a.val p) _).trans_lt
      ((add_lt_add (hq _ a.property) (hp a)).trans_eq (add_halves _))
  choose Q hQ using h
  let e := Fintype.equivFin (Selected (pin G D m) n)
  refine ⟨fun i j => if e i ≤ e j then Q i j else Q j i,?_,?_⟩
  · intro i j
    rcases lt_trichotomy (e i) (e j) with h|h|h
    · simp [h.le,not_le.mpr h]
    · rw [e.injective h]
    simp [h.le,not_le.mpr h]
  intro a i j
  dsimp only
  split
  · exact hQ _ _ _
  rw [(fixed G P g m hk v a 0).hs i j]
  exact hQ _ _ _

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.cov_approx


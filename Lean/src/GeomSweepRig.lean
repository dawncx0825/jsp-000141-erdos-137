import GeomSweepBlocks

noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField Clock
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] [Nonempty X] (v : InfinitePlace E)
open Filter Topology

open MvPolynomial

namespace Rack
variable {G P g hk v} (L : Rack G P g n)
  {U : Joint.Common E} {M T C u ε : ℝ} (d : Tuning G P g hk U C n M T u ε)
  (hd : ∀ v m, M ≤ T^2*(d v m).r) (b : ℕ) (v : InfinitePlace E)
  (h : Prepared G P g hk C v n T u M)
  (Q₀ : MvPolynomial ((routing G P g n).ports b) (AlgebraicClosure E))
  (hQ : High (load G P g hk C v n T u b) (M/b) Q₀)
  (z : (routing G P g n).Vars b → ℂ) (τ : AlgebraicClosure E →+* ℂ)
  (he : τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding)
local notation "J₀" => L.couple d b v hd h Q₀ hQ

omit [Nonempty X] in
theorem no_cross (p t : Paths G D n) (hp : colour G p ≠ colour G t) :
    (J₀).cov p t = 0 := by
  obtain ⟨⟨a,i⟩,rfl⟩ := (partition G D n).surjective p
  obtain ⟨⟨c,j⟩,rfl⟩ := (partition G D n).surjective t
  refine block_off (partition G D n) _ _ _ _ _ ?_
  change colour G (project G a i) ≠ colour G (project G c j) at hp
  rwa [colour_project,colour_project] at hp

omit [Nonempty X] in
theorem no_ordinary (s : Strand G D n) : (J₀).cov (path G s) (path G s) = 0 :=
  block_eq (partition G D n) (L.row b v) (.inl s) () ()

omit [Nonempty X] in
include he in
theorem reading_z :
    piece D (cov G P g C (rig J₀) τ z) m =
      rotate (spinTop G P g m b C z) ((L v m).priceZ v (point G P g m z)) := by
  funext i j
  change (Real.exp (-2*C):ℂ) * eval₂Hom τ z
    (warp (jointBlocks (partition G D n) (L.row b v) ((partition G D n) ⟨.inr m,i⟩)
      ((partition G D n) ⟨.inr m,j⟩))) = _
  rw [block_eq]
  exact (L v m).eval_links v b z τ he C i j

omit [Nonempty X] in
include he in
set_option maxHeartbeats 700000 in
theorem reading_w (x : ((G.mux P).grid g n).Assign b) :
    Hermite.restrict (partition G D n) (response G P g C (rig J₀) τ z x) (.inr m) =
      Hermite.phase (spinTop G P g m b C z) ((L v m).priceW v (point G P g m z) τ b x) := by
  funext i
  let p : Selected (pin G D m) n := i
  change response G P g C (rig J₀) τ z x p.val = _
  simp only [response,linear,Outlet.model,Outlet.V,Outlet.cross,rig,Routing.wire,Routing.first,
    couple,map_zero,zero_mul,show warp (0 : MvPolynomial ((routing G P g n).ports b) (AlgebraicClosure E)) = 0 from by simp [warp],sum_const_zero,add_zero,marked,Adjustment.full_at_mark]
  exact (L v m).eval_arm v b z τ he C p x

end Rack


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.Rack.reading_z
#print axioms Erdos137.Relative.Multiplex.Gather.Rack.reading_w

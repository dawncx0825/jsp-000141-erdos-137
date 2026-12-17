import GeomSweepWireEval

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
open Filter Topology

open MvPolynomial

section
variable {I J W : Type} [Zero W] {S : I → Type}
    (e : (Σ a, S a) ≃ J) (F : ∀ a, S a → S a → W)

def pairBlock (p q : Σ a, S a) : W :=
  if h : q.1 = p.1 then F p.1 p.2 (h ▸ q.2) else 0

def jointBlocks (p q : J) : W := pairBlock F (e.symm p) (e.symm q)

omit [Fintype X] in
theorem block_eq (a : I) (p q : S a) :
    jointBlocks e F (e ⟨a,p⟩) (e ⟨a,q⟩) = F a p q := by
  rw [jointBlocks,e.symm_apply_apply,e.symm_apply_apply,pairBlock,dite_eq_left rfl]

omit [Fintype X] in
theorem block_off (a b : I) (p : S a) (q : S b) (h : a ≠ b) :
    jointBlocks e F (e ⟨a,p⟩) (e ⟨b,q⟩) = 0 := by
  rw [jointBlocks,e.symm_apply_apply,e.symm_apply_apply,pairBlock,dite_eq_right h.symm]

omit [Fintype X] in
theorem block_symm (hs : ∀ a p q, F a p q = F a q p) (p q : J) :
    jointBlocks e F p q = jointBlocks e F q p := by
  obtain ⟨⟨a,x⟩,rfl⟩ := e.surjective p
  obtain ⟨⟨b,y⟩,rfl⟩ := e.surjective q
  by_cases h : a = b
  · subst b; rw [block_eq,block_eq,hs]
  rw [block_off _ _ _ _ _ _ h,block_off _ _ _ _ _ _ (Ne.symm h)]

omit [Fintype X] in
theorem block_test (L : W → Prop) (h₀ : L 0) (hs : ∀ a p q, L (F a p q)) (p q : J) :
    L (jointBlocks e F p q) := by
  unfold jointBlocks pairBlock
  split
  · apply hs
  exact h₀
end

abbrev Rack (n : ℕ) := ∀ (_v : InfinitePlace E) (m : Mark G), Circuit G P g m n

namespace Rack
variable {G P g hk v} (L : Rack G P g n)
    {U : Joint.Common E} {M T C u ε : ℝ} (d : Tuning G P g hk U C n M T u ε)
    (hd : ∀ v m, M ≤ T^2*(d v m).r) (b : ℕ) (v : InfinitePlace E)

def fullSet : FullSet d := fun v m => (L v m).device hk v (d v m)

def adjust (hd : ∀ v m, M ≤ T^2*(d v m).r) : Adjustment d v b where
  r m := (L v m).offset b
  safe m p := (L v m).high_offset b p (d v m) (hd v m)

def row : ∀ a, members G D n a → members G D n a →
    MvPolynomial ((routing G P g n).ports b) (AlgebraicClosure E)
  | .inl _ => fun _ _ => 0
  | .inr m => (L v m).links b

omit [Fintype X] in
theorem row_symm : ∀ a i j, L.row b v a i j = L.row b v a j i := by
  rintro (_|m) i j
  · rfl
  exact (L v m).link_sym b _ _

include hd in
theorem row_safe : ∀ a i j, High (load G P g hk C v n T u b) (M/b) (L.row b v a i j) := by
  rintro (_|m) i j
  · exact High.zero
  exact (L v m).high_links b _ _ (d v m) (hd v m)

def couple (hd : ∀ v m, M ≤ T^2*(d v m).r)
    (h : Prepared G P g hk C v n T u M)
    (Q : MvPolynomial ((routing G P g n).ports b) (AlgebraicClosure E))
    (hQ : High (load G P g hk C v n T u b) (M/b) Q) :
    (routing G P g n).Coupling (combine h ((L.adjust d b v hd).fullFamily (L.fullSet d))) where
  c _ _ := 0
  ordered _ _ h := False.elim (h rfl)
  cov := jointBlocks (partition G D n) (L.row b v)
  sym := block_symm _ _ (L.row_symm b v)
  safe := block_test _ _ _ High.zero (L.row_safe d hd b v)
  scalar := Q
  bound := hQ

end Rack

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.Rack.couple

import GeomArm

/- Complete a family of marked rows by the ordinary ones without
   requesting any further algebraic choices. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators Topology
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} {κ M ε T u : ℝ}
  (hk : 0 < κ) (C : ℝ) (v : InfinitePlace E) [Fintype X] [Nonempty X]

def ordinaryPath (p : Paths G D n) : Prop := ∃ s, path G s = p

omit [Fintype D] [Fintype X] [Nonempty X] [DecidableEq D] in
theorem nonordinary (m : Mark G) (p : Clock.Selected (pin G D m) n) :
    ¬ ordinaryPath G p.val := by
  obtain ⟨j,hj⟩ := p.property
  rintro ⟨s,hs⟩
  have he := hj.trans (congrArg Sigma.fst hs.symm)
  cases he

def load (n : ℕ) (T u : ℝ) (b : ℕ) :=
  (routing G P g n).weights (adjust G P g C (rad G P g hk C v n)) κ T C u b

def Prepared (n : ℕ) (T u M : ℝ) :=
  ∀ b : ℕ, ∀ p : Paths G D n,
    High (load G P g hk C v n T u b) (M/b) ((routing G P g n).subtract b p) ∧
      ∀ x, High (view G P g κ T C u M b (rad G P g hk C v n)) 0
        ((routing G P g n).ordinary T b p x)

omit [Nonempty X] in
theorem prepared (n : ℕ) (u : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ T in atTop, Prepared G P g hk C v n T u M :=
  Routing.safe_ordinary _ _ _ _ _ _ hM

variable {G P g hk C v} {b : ℕ}
  (h : Prepared G P g hk C v n T u M)
  (Y : ∀ p, ¬ ordinaryPath G p →
    (routing G P g n).Arm T b (load G P g hk C v n T u b) (M/b) p)

def combine (p : Paths G D n) :
    (routing G P g n).Arm T b (load G P g hk C v n T u b) (M/b) p :=
  if hp : ordinaryPath G p then
    (routing G P g n).standard p (head G P g p).choose (head G P g p).choose_spec (h b p)
  else Y p hp

omit [Nonempty X] in
theorem marked (m : Mark G) (p : Clock.Selected (pin G D m) n) :
    combine h Y p.val = Y p.val (nonordinary G m p) :=
  dite_eq_right (nonordinary G m p)

variable (L : (routing G P g n).Coupling (combine h Y))

omit [Nonempty X] in
theorem original (L : (routing G P g n).Coupling (combine h Y))
    (x : ((G.mux P).grid g n).Assign b) (s : Strand G D n) :
    ((routing G P g n).wire (combine h Y) L).V (path G s) *
      ((routing G P g n).wire (combine h Y) L).z x (path G s) =
      (routing G P g n).ordinary T b (path G s) x := by
  have hs : ordinaryPath G (path G s) := ⟨s,rfl⟩
  simp only [Outlet.V,Routing.wire,Routing.first,combine,dite_eq_left hs,Routing.standard]
  exact Routing.factor_head _ _ _ _ _ _ (head G P g (path G s)).choose_spec

omit [Nonempty X] in
theorem affine (L : (routing G P g n).Coupling (combine h Y))
    (s : Strand G D n) :
    ((routing G P g n).wire (combine h Y) L).r (path G s) =
      (routing G P g n).subtract b (path G s) := by
  have hs : ordinaryPath G (path G s) := ⟨s,rfl⟩
  simp only [Routing.wire,combine,dite_eq_left hs,Routing.standard]

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.prepared
#print axioms Erdos137.Relative.Multiplex.Gather.original
#print axioms Erdos137.Relative.Multiplex.Gather.affine

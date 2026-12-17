import GeomLargeScore

/- Construct ordinary and marked rows in one coordinate system.
   Every row can select any variable common to its original paths.
   Only the quotient after removing this variable is deformed. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Routing
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Newton Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField
open scoped Classical BigOperators

variable {E X J D : Type} [Field E] [NumberField E] [Fintype J] [Fintype D]
  {A : Env X} {N : ℕ} {P : Mux E A J D N} (R : Routing P)
  {T M : ℝ} {b : ℕ} {w : R.ports b → ℝ}

structure Arm (T : ℝ) (b : ℕ) (w : R.ports b → ℝ) (M : ℝ) (i : D) where
  start : R.ι i
  z : P.Assign b → MvPolynomial (R.Vars b) (AlgebraicClosure E)
  seed : ∀ x, MvPolynomial.X (.inl ⟨i,start⟩) * specialize (z x) =
    (R.experiment (algebraMap E (AlgebraicClosure E)) T b).poly i x
  high : ∀ x, High (shiftWeight w M) 0 (MvPolynomial.X (R.coord b i start) * z x)
  integral : ∀ x, z x ∈ intPoly _ _
  offset : MvPolynomial (R.ports b) (AlgebraicClosure E)
  safe : High w M offset

variable [Fintype X]

def standard (i : D) (a : R.ι i) (ha : ∀ t, a ∈ R.path i (R.slot i t))
    (h : High w M (R.subtract b i) ∧
      ∀ x, High (shiftWeight w M) 0 (R.ordinary T b i x)) : Arm R T b w M i where
  start := a
  z := R.suffix T b i a
  seed x := R.suffix_seed T b i a x ha
  high x := by rw [R.factor_head T b i a x ha]; exact h.2 x
  integral x := R.suffix_int T b i a x
  offset := R.subtract b i
  safe := h.1

variable (Y : ∀ i, R.Arm T b w M i)

def first (i : D) : R.ports b := .inl ⟨i,(Y i).start⟩

structure Coupling (Y : ∀ i, R.Arm T b w M i) where
  c : D → D → AlgebraicClosure E
  ordered : ∀ i j, c i j ≠ 0 → w (R.first Y j) + M ≤ w (R.first Y i)
  cov : D → D → MvPolynomial (R.ports b) (AlgebraicClosure E)
  sym : ∀ i j, cov i j = cov j i
  safe : ∀ i j, High w M (cov i j)
  scalar : MvPolynomial (R.ports b) (AlgebraicClosure E)
  bound : High w M scalar

def wire (L : R.Coupling Y) : R.Terminal T b where
  coord := R.first Y
  z x i := (Y i).z x
  seed x i := (Y i).seed x
  c := L.c
  r i := (Y i).offset
  cov := L.cov
  cov_symm := L.sym
  scalar := L.scalar

omit [Fintype X] in
theorem wire_safe (L : R.Coupling Y) (hm : 0 ≤ M) :
    (R.wire Y L).SafeProbe w M :=
  ⟨fun x i => (Y i).high x,fun x i => (Y i).integral x,
    hm,L.bound,fun i => (Y i).safe,L.safe,L.ordered⟩

end Erdos137.Relative.Multiplex.Routing
#print axioms Erdos137.Relative.Multiplex.Routing.standard
#print axioms Erdos137.Relative.Multiplex.Routing.wire_safe

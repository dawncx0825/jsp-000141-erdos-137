import GeomJoint
import ArchStep

/-! Data for S, Thm A. The mass in reciprocal coordinates already
includes κ. The leftover test is paid with the original κ * fee.
The proposition Joint.Pays is a missing strengthening of the ordinary
WindowPrice.System product formula. -/
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Filter Finset NumberField Erdos137.Trace
open scoped Classical BigOperators ComplexConjugate
noncomputable section

variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}

structure Pieces (E : Type) [Field E] [NumberField E] where
  N : ℕ
  pos : 0 < N
  band : Fin N → Band
  label : Fin N → Gal(E/ℚ)
  apart : ∀ i j, i < j → label i = label j →
    (band i).hi ≤ (band j).lo ∨ (band j).hi ≤ (band i).lo

namespace Pieces
variable (J : Pieces E) (κ : ℝ)

def p (i : Fin J.N) := κ / (J.band i).lo
def q (i : Fin J.N) := κ / (J.band i).hi
def m (i : Fin J.N) := J.p κ i - J.q κ i
def width := ∑ i, J.m κ i

theorem width_eq : J.width κ = κ * ∑ i, (J.band i).width := by
  unfold width m p q Band.width
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem width_pos (hk : 0 < κ) : 0 < J.width κ := by
  let : NeZero J.N := ⟨J.pos.ne'⟩
  rw [J.width_eq]
  exact mul_pos hk (sum_pos (fun i _ => (J.band i).width_pos) univ_nonempty)

def diag (i : Fin J.N) :=
  (1-Real.eulerMascheroniConstant)*J.m κ i +
    logPart (J.p κ i) - logPart (J.q κ i) - logPart (J.m κ i)

def crossed (σ : E →+* ℂ) (i j : Fin J.N) :=
  if J.label i = J.label j then
    if J.p κ i ≤ J.q κ j then gapCost (J.q κ i) (J.p κ i) (J.q κ j) (J.p κ j)
    else gapCost (J.q κ j) (J.p κ j) (J.q κ i) (J.p κ i)
  else if ∀ x, σ (J.label i x) = conj (σ (J.label j x)) then
    plusCost (J.q κ i) (J.p κ i) (J.q κ j) (J.p κ j)
  else 0

def arch := 𝔼 σ : E →+* ℂ,
  ((∑ i, J.diag κ i) - ∑ i, ∑ j ∈ Ioi i, J.crossed κ σ i j) / 2

end Pieces

def act (g : Gal(E/ℚ)) (x : 𝓞 E) : 𝓞 E := ⟨g x, x.property.map g⟩

structure Batch (E : Type) [Field E] [NumberField E] {X : Type} (A : Env X) where
  J : Pieces E
  d : ℕ
  pos : 0 < d
  I : Fin d → Sector
  ω : ℝ
  mass : ∀ i, (I i).mass = ω
  signal : Fin d → X → 𝓞 E
  typed : ∀ i, A.Typed (I i) (signal i)
  top : Fin d → Fin J.N → ℝ
  Y : ℝ
  nonneg : 0 ≤ Y

namespace Batch
variable (B : Batch E A)

def test : Test E A :=
  ∑ i, ∑ j, Test.win
    (Win.marker (B.I i) _ ((B.typed i).post (act (B.J.label j))))
    (B.J.band j) (B.top i j)

def Admissible [Finite X] : Prop :=
  letI := Fintype.ofFinite X
  (𝔼 i : Fin B.d, 𝔼 σ : E →+* ℂ, 𝔼 x : X,
    ‖σ (B.signal i x : E) - (𝔼 z : X, σ (B.signal i z : E))‖^2) ≤ B.Y^2

def cost (κ : ℝ) (f : ℕ → ℝ → ℝ) :=
  B.ω*B.d*(B.J.arch κ + B.J.width κ * f B.J.N B.Y)

end Batch

variable [Finite X] [Nonempty X]

structure Plan (E : Type) [Field E] [NumberField E] {X : Type} (A : Env X) where
  rest : Test E A
  count : ℕ
  group : Fin count → Batch E A

def Plan.test (G : Plan E A) := G.rest + ∑ i, (G.group i).test
def Plan.budget (G : Plan E A) (κ : ℝ) (f : ℕ → ℝ → ℝ) :=
  κ*G.rest.fee + ∑ i, (G.group i).cost κ f

/-- The condition is on one common calibrated system, not a hypothesis
about arbitrary window systems. -/
def Pays (P : WindowPrice.System E) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} (κ : ℝ), 0 < κ →
    ∀ G : Plan E A, (∀ i, (G.group i).Admissible) →
      WindowPF P κ G.test (G.budget κ f)

theorem ordinary_plan {P : WindowPrice.System E} {κ : ℝ} (hk : 0 < κ)
    (G : Plan E A) (h : G.count = 0) (f : ℕ → ℝ → ℝ) :
    WindowPF P κ G.test (G.budget κ f) := by
  rcases G with ⟨t,n,g⟩
  change n = 0 at h
  subst n
  simpa [Plan.test,Plan.budget] using ordinaryPF P hk t

theorem of_plan {P : WindowPrice.System E} {f : ℕ → ℝ → ℝ} (pay : Pays P f)
    {κ : ℝ} (hk : 0 < κ) {t : Test E A} {F : ℝ} (G : Plan E A)
    (hG : ∀ i, (G.group i).Admissible) (ht : G.test = t)
    (hb : G.budget κ f ≤ F) : WindowPF P κ t F := by
  subst t
  intro V hV
  exact (pay κ hk G hG V hV).trans (add_le_add le_rfl hb)

end
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.ordinary_plan
#print axioms Erdos137.Relative.Joint.of_plan

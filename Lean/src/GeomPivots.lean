import GeomLabels

/- The logarithmic identity S A.7 with translated endpoints.  The
   coefficients a,b remain unshifted throughout the pivot calculation. -/
noncomputable section
namespace Erdos137.Relative.Joint.Spacing.Lines
open Finset Real Erdos137.Trace
open scoped Classical

variable {N : ℕ} {m : Fin N → ℝ} (D : Lines m) {r L : ℝ}

def neighbors (i : Fin N) :=
  D.pairs i ∪ univ.filter fun j => i ∈ D.pairs j

theorem linked {i j : Fin N} : j ∈ D.neighbors i ↔ j ∈ D.pairs i ∨ i ∈ D.pairs j := by
  simp [neighbors]

theorem one_way {i j : Fin N} (h : j ∈ D.pairs i) : i ∉ D.pairs j :=
  fun h' => (D.inc i j h).asymm (D.inc j i h')

theorem collect (f : Fin N → Fin N → ℝ) :
    (∑ i, ∑ j ∈ D.neighbors i, f i j) =
    ∑ i, ∑ j ∈ D.pairs i, (f i j + f j i) := by
  have hd (i) : Disjoint (D.pairs i) (univ.filter fun j => i ∈ D.pairs j) :=
    disjoint_left.mpr fun j h h' => D.one_way h (mem_filter.mp h').2
  unfold neighbors
  simp_rw [sum_union (hd _),sum_add_distrib,sum_filter]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  simp

def forward (d : ℝ) (i j : Fin N) :=
  let x := D.start d
  let y := D.finish d
  if j ∈ D.pairs i then (y j-y i)/(x j-y i)
  else (y i-x j)/(y i-y j)

def backward (d : ℝ) (i j : Fin N) :=
  let x := D.start d
  let y := D.finish d
  if j ∈ D.pairs i then (y j-x i)/(x j-x i)
  else (x i-x j)/(x i-y j)

theorem gap₄ {d : ℝ} (hd : 0 < d) {i j : Fin N} (h : j ∈ D.pairs i) :
    0 < D.start d j - D.finish d i ∧ 0 < D.start d j - D.start d i ∧
    0 < D.finish d j - D.finish d i ∧ 0 < D.finish d j - D.start d i := by
  have hi : D.start d i < D.finish d i :=
    sub_pos.mp (by rw [D.moved_width]; exact D.positive _)
  have hj : D.start d j < D.finish d j :=
    sub_pos.mp (by rw [D.moved_width]; exact D.positive _)
  have hb := hd.trans_le (D.gap hd i j h)
  have h' := sub_pos.mp hb
  exact ⟨hb,sub_pos.mpr (hi.trans h'),sub_pos.mpr (h'.trans hj),
    sub_pos.mpr (hi.trans (h'.trans hj))⟩

theorem ratio_pos {d : ℝ} (hd : 0 < d) {i j : Fin N} (h : j ∈ D.neighbors i) :
    0 < D.forward d i j ∧ 0 < D.backward d i j := by
  rcases D.linked.mp h with h | h
  · rcases D.gap₄ hd h with ⟨h₁,h₂,h₃,h₄⟩
    simp only [forward,backward,ite_eq_left h]
    exact ⟨div_pos h₃ h₁,div_pos h₄ h₂⟩
  · rcases D.gap₄ hd h with ⟨h₁,h₂,h₃,h₄⟩
    simp only [forward,backward,ite_eq_right (D.one_way h)]
    exact ⟨div_pos h₄ h₃,div_pos h₂ h₁⟩

def F (d : ℝ) (i : Fin N) := m i * ∏ j ∈ D.neighbors i, D.forward d i j
def F' (d : ℝ) (i : Fin N) := m i * ∏ j ∈ D.neighbors i, D.backward d i j

theorem pivots_pos {d : ℝ} (hd : 0 < d) (i : Fin N) :
    0 < D.F d i ∧ 0 < D.F' d i :=
  ⟨mul_pos (D.positive i) (prod_pos fun _ h => (D.ratio_pos hd h).1),
   mul_pos (D.positive i) (prod_pos fun _ h => (D.ratio_pos hd h).2)⟩

theorem pivot_eq (hr : 0 < r) (hl : 0 < L) (i : Fin N) :
    (D.spacing r L hr hl).pivot i = D.F (r/L) i := by
  unfold Data.pivot F
  congr 1
  apply prod_congr rfl
  intro j _
  dsimp only [spacing,forward]
  split <;> rw [← D.moved_width (r/L) j] <;> ring

theorem term {d : ℝ} (hd : 0 < d) (i : Fin N) :
    D.b i * log (D.F d i) - D.a i * log (D.F' d i) =
    logPart (m i) + ∑ j ∈ D.neighbors i,
      (D.b i * log (D.forward d i j) - D.a i * log (D.backward d i j)) := by
  have hf (j) (h : j ∈ D.neighbors i) := (D.ratio_pos hd h).1
  have hb (j) (h : j ∈ D.neighbors i) := (D.ratio_pos hd h).2
  rw [F,F',log_mul (D.positive i).ne' (prod_pos hf).ne',
    log_mul (D.positive i).ne' (prod_pos hb).ne',
    log_prod (fun j h => (hf j h).ne'),log_prod (fun j h => (hb j h).ne'),
    logPart,sum_sub_distrib,← mul_sum,← mul_sum,← D.width i]
  ring

theorem terms (hr : 0 < r) (hl : 0 < L) :
    (∑ i, (D.b i * log (D.F (r/L) i) - D.a i * log (D.F' (r/L) i))) =
    (∑ i, logPart (m i)) + (D.spacing r L hr hl).kernel := by
  simp_rw [D.term (div_pos hr hl),sum_add_distrib]
  congr 1
  rw [D.collect (fun i j => D.b i * log (D.forward (r/L) i j) -
    D.a i * log (D.backward (r/L) i j))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  change j ∈ D.pairs i at hj
  change _ = mixed (D.a i) (D.b i) (D.a j) (D.b j) ((D.spacing r L hr hl).shift i j)
  rw [← D.interaction hr hl hj]
  simp only [forward,backward,ite_eq_left hj,ite_eq_right (D.one_way hj)]
  ring

end Erdos137.Relative.Joint.Spacing.Lines
#print axioms Erdos137.Relative.Joint.Spacing.Lines.terms
#print axioms Erdos137.Relative.Joint.Spacing.Lines.pivot_eq

namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Finset NumberField Erdos137.Trace Real
open scoped Classical BigOperators ComplexConjugate

variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}
namespace Pieces
variable (J : Pieces E) (σ : E →+* ℂ) {κ R : ℝ}

def ldiag (hk : 0 < κ) (d : ℝ) (i : Fin J.N) :=
  if J.positive σ i then √((J.lines σ hk).F d i) else √((J.lines σ hk).F' d i)

def udiag (hk : 0 < κ) (d : ℝ) (i : Fin J.N) :=
  if J.positive σ i then (√((J.lines σ hk).F' d i))⁻¹ else (√((J.lines σ hk).F d i))⁻¹

theorem diagonals (hk : 0 < κ) {d : ℝ} (hd : 0 < d) (i : Fin J.N) :
    0 < J.ldiag σ hk d i ∧ 0 < J.udiag σ hk d i := by
  rcases (J.lines σ hk).pivots_pos hd i with ⟨h,h'⟩
  unfold ldiag udiag
  split <;> constructor <;> positivity

theorem log_diagonals (hk : 0 < κ) {d Z : ℝ} (hd : 0 < d) (hz : 0 < Z) (i : Fin J.N) :
    let D := J.lines σ hk
    J.p κ i * log (J.ldiag σ hk d i / Z) + J.q κ i * log (Z * J.udiag σ hk d i) =
    (D.b i * log (D.F d i) - D.a i * log (D.F' d i))/2 - J.m κ i * log Z := by
  rcases J.diagonals σ hk hd i with ⟨h₁,h₂⟩
  rcases (J.lines σ hk).pivots_pos hd i with ⟨h,h'⟩
  dsimp only
  rw [log_div h₁.ne' hz.ne',log_mul hz.ne' h₂.ne']
  change _ = (J.rightEnd κ σ i * log ((J.lines σ hk).F d i) -
    J.leftEnd κ σ i * log ((J.lines σ hk).F' d i))/2 - J.m κ i * log Z
  unfold ldiag udiag rightEnd leftEnd
  rw [show J.m κ i = J.p κ i - J.q κ i from rfl]
  split <;> rw [log_inv,Real.log_sqrt h.le,Real.log_sqrt h'.le] <;> ring

def price (κ : ℝ) (L U : Fin J.N → ℝ) :=
  (∑ i, (J.p κ i * (log (J.p κ i) - eulerMascheroniConstant) -
    J.q κ i * (log (J.q κ i) - eulerMascheroniConstant)))/2 -
  ∑ i, (J.p κ i * log (L i) + J.q κ i * log (U i))

theorem price_eq (hk : 0 < κ) (hR : 0 < R) {Z : ℝ} (hz : 0 < Z) :
    let d := J.width κ / R
    J.price κ (fun i => J.ldiag σ hk d i / Z) (fun i => Z * J.udiag σ hk d i) =
      ((∑ i, J.diag κ i) - (J.shifted σ hk hR).kernel)/2 +
       J.width κ * (log Z - 1/2) := by
  have hw := J.width_pos κ hk
  have hsum := (J.lines σ hk).terms hw hR
  have ht :
      (∑ i, (J.p κ i * (log (J.p κ i) - eulerMascheroniConstant) -
      J.q κ i * (log (J.q κ i) - eulerMascheroniConstant))) =
      (∑ i, J.diag κ i) + (∑ i, logPart (J.m κ i)) - J.width κ := by
    rw [width,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold diag m logPart; ring
  dsimp only [price,shifted]
  simp_rw [J.log_diagonals σ hk (div_pos hw hR) hz]
  rw [ht,sum_sub_distrib,← Finset.sum_div,← sum_mul,hsum]
  unfold width
  ring

end Pieces

namespace Batch
variable [Finite X] (B : Batch E A) {κ : ℝ}

def spacing (κ : ℝ) := B.J.width κ / log (B.Y+2)
def lower (hk : 0 < κ) (σ : E →+* ℂ) (i : Fin B.J.N) :=
  B.J.ldiag σ hk (B.spacing κ) i / (B.Y+1)
def upper (hk : 0 < κ) (σ : E →+* ℂ) (i : Fin B.J.N) :=
  (B.Y+1) * B.J.udiag σ hk (B.spacing κ) i

theorem price_le (hk : 0 < κ) (i : Fin B.d) (σ : E →+* ℂ) {M : ℝ}
    (h : M ≤ (B.varianceBill κ i σ +
      2 * ∑ j, (B.J.lines σ hk).F (B.spacing κ) j) / (2*(B.Y+1)^2)) :
    M + B.J.price κ (B.lower hk σ) (B.upper hk σ) ≤ B.shiftedPrice hk i σ := by
  have he := B.J.price_eq σ hk B.log_pos (show 0 < B.Y+1 by linarith [B.nonneg])
  unfold lower upper spacing
  rw [add_comm,he,shiftedPrice]
  apply add_le_add le_rfl
  simpa only [moved,Pieces.shifted,Spacing.Lines.pivot_eq,spacing] using h

theorem price_cost (hk : 0 < κ) (hb : B.Admissible)
    (M : Fin B.d → (E →+* ℂ) → ℝ)
    (h : ∀ i σ, M i σ ≤ (B.varianceBill κ i σ +
      2 * ∑ j, (B.J.lines σ hk).F (B.spacing κ) j) / (2*(B.Y+1)^2)) :
    B.ω * (∑ i, 𝔼 σ, (M i σ + B.J.price κ (B.lower hk σ) (B.upper hk σ))) ≤
      B.cost κ Erdos137.Up.loose := by
  let : NeZero B.d := ⟨B.pos.ne'⟩
  have hω : 0 ≤ B.ω := by rw [← B.mass 0]; exact MeasureTheory.measureReal_nonneg
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hω) (B.shifted_cost hk hb)
  exact sum_le_sum fun i _ => expect_le_expect fun σ _ => B.price_le hk i σ (h i σ)

end Batch
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.Pieces.price_eq
#print axioms Erdos137.Relative.Joint.Batch.price_cost


import GeomGroups

/- Fixed-list alternative to the uniform spacing optimization of S A.8.
   A log-sized reciprocal spacing suffices when the number of pieces is
   fixed. The two elementary estimates work up to exact contact. -/
noncomputable section
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Filter Finset NumberField Erdos137.Trace Real MeasureTheory
open scoped Classical BigOperators ComplexConjugate

namespace Spacing

def loose (N : ℕ) (Y : ℝ) :=
  let L := Real.log (Y+2)
  Real.log (Y+1) + (N:ℝ)^3/L + (1+L)^N/(Y+1)^2

def mixed (a b c d t : ℝ) :=
  (d-a)*log (d-a+t) - (d-b)*log (d-b+t) -
  (c-a)*log (c-a+t) + (c-b)*log (c-b+t)

theorem log_increment {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ s * log (s+t) - logPart s ∧ s * log (s+t) - logPart s ≤ t := by
  rcases hs.eq_or_lt with he | he
  · subst s
    simp [logPart,ht]
  unfold logPart
  constructor
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (log_le_log he (le_add_of_nonneg_right ht)) he.le)
  rw [← mul_sub,← log_div (by positivity) he.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) he.le).trans ?_
  rw [mul_sub,mul_div_cancel₀ _ he.ne',mul_one,add_sub_cancel_left]

theorem mixed_loss {a b c d t : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ht : 0 ≤ t) : (gapCost a b c d - mixed a b c d t)/2 ≤ t := by
  unfold gapCost mixed
  linarith only [(log_increment (sub_nonneg.mpr (hab.trans (hbc.trans hcd))) ht).1,
    (log_increment (sub_nonneg.mpr (hbc.trans hcd)) ht).2,
    (log_increment (sub_nonneg.mpr (hab.trans hbc)) ht).2,
    (log_increment (sub_nonneg.mpr hbc) ht).1]

/-- The distance used in the pivot ratio is measured after inserting
    the extra gaps. Each active factor has denominator at least r/L. -/
theorem pivot_factor {r L m D : ℝ} (hr : 0 < r) (hl : 0 < L)
    (hm : 0 ≤ m) (hm' : m ≤ r) (hd : r/L ≤ D) :
    0 ≤ (D+m)/D ∧ (D+m)/D ≤ 1 + L := by
  have hp := (div_pos hr hl).trans_le hd
  have he := (div_le_iff₀ hl).mp hd
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by nlinarith only [he,hm'])⟩

variable {N : ℕ}

/-- A signed line of pieces can contain multiple disjoint label pairs.
    Within a pair the mixed log differences use the original endpoints,
    with a translation of one spacing per order step. -/
structure Data (m : Fin N → ℝ) (r L : ℝ) where
  pairs : Fin N → Finset (Fin N)
  a : Fin N → ℝ
  b : Fin N → ℝ
  width : ∀ i, b i - a i = m i
  order : ∀ i j, j ∈ pairs i → b i ≤ a j
  steps : Fin N → Fin N → ℕ
  small : ∀ i j, j ∈ pairs i → steps i j ≤ N
  factors : Fin N → Finset (Fin N)
  dist : Fin N → Fin N → ℝ
  spaced : ∀ i j, j ∈ factors i → r/L ≤ dist i j

namespace Data
variable {m : Fin N → ℝ} {r L : ℝ} (D : Data m r L)

def shift (i j : Fin N) := (D.steps i j : ℝ) * (r / L)

def loss :=
  ∑ i, ∑ j ∈ D.pairs i, (gapCost (D.a i) (D.b i) (D.a j) (D.b j) -
    mixed (D.a i) (D.b i) (D.a j) (D.b j) (D.shift i j))/2

def pivot (i : Fin N) :=
  m i * ∏ j ∈ D.factors i, (D.dist i j + m j) / D.dist i j

theorem loss_le (hr : 0 < r) (hl : 0 < L) (hm : ∀ i, 0 ≤ m i) :
    D.loss ≤ r * ((N:ℝ)^3 / L) := by
  have ha (i) : D.a i ≤ D.b i := sub_nonneg.mp (by rw [D.width]; exact hm i)
  calc
    _ ≤ ∑ _ : Fin N, ∑ _ : Fin N, (N:ℝ)*(r/L) := by
      refine sum_le_sum fun i _ => ?_
      refine le_trans (b := ∑ _j ∈ D.pairs i, (N:ℝ)*(r/L)) ?_
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
      refine sum_le_sum fun j hj => ?_
      have h : 0 ≤ D.shift i j := by unfold shift; positivity
      exact (mixed_loss (ha i) (D.order i j hj) (ha j) h).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (D.small i j hj)) (by positivity))
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem trace_le (hr : 0 < r) (hl : 0 < L) (hm : ∀ i, 0 ≤ m i)
    (hw : ∑ i, m i = r) :
    (∑ i, D.pivot i) ≤ r * (1+L)^N := by
  conv_rhs => rw [← hw,Finset.sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hm i)
  have hf (j) (hj : j ∈ D.factors i) := pivot_factor hr hl (hm j)
    ((single_le_sum (f := m) (fun j _ => hm j) (mem_univ j)).trans_eq hw) (D.spaced i j hj)
  refine le_trans (b := ∏ _j ∈ D.factors i, (1+L))
    (Finset.prod_le_prod₀ (fun j hj => (hf j hj).1) (fun j hj => (hf j hj).2)) ?_
  rw [prod_const]
  exact pow_le_pow_right₀ (le_add_of_nonneg_right hl.le)
    ((card_le_univ _).trans_eq (Fintype.card_fin N))

end Data
end Spacing

variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}

def Pieces.archAt (J : Pieces E) (κ : ℝ) (σ : E →+* ℂ) :=
  ((∑ i, J.diag κ i) - ∑ i, ∑ j ∈ Ioi i, J.crossed κ σ i j) / 2

theorem Pieces.m_pos (J : Pieces E) {κ : ℝ} (hk : 0 < κ) (i : Fin J.N) :
    0 < J.m κ i := by
  have h : J.m κ i = κ * (J.band i).width := by unfold m p q Band.width; ring
  rw [h]
  exact mul_pos hk (J.band i).width_pos

namespace Batch

def permute (g : Gal(E/ℚ)) : (E →+* ℂ) ≃ (E →+* ℂ) where
  toFun σ := σ.comp g.toRingEquiv.toRingHom
  invFun σ := σ.comp g.symm.toRingEquiv.toRingHom
  left_inv σ := by
    ext x
    change σ (g (g.symm x)) = _
    rw [AlgEquiv.apply_symm_apply]
  right_inv σ := by
    ext x
    change σ (g.symm (g x)) = _
    rw [AlgEquiv.symm_apply_apply]

variable [Finite X] (B : Batch E A)

def variance (i : Fin B.d) (σ : E →+* ℂ) :=
  letI := Fintype.ofFinite X
  𝔼 x : X, ‖σ (B.signal i x : E) - (𝔼 z : X, σ (B.signal i z : E))‖^2

def varianceBill (κ : ℝ) (i : Fin B.d) (σ : E →+* ℂ) :=
  ∑ j, B.J.m κ j * B.variance i (permute (B.J.label j) σ)

theorem variance_average (κ : ℝ) :
    (𝔼 i, 𝔼 σ, B.varianceBill κ i σ) =
      B.J.width κ * (𝔼 i, 𝔼 σ, B.variance i σ) := by
  unfold varianceBill Pieces.width
  simp_rw [expect_sum_comm,← Finset.mul_expect]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun j _ => congrArg (B.J.m κ j * ·) ?_
  refine expect_congr rfl fun i _ => ?_
  exact Fintype.expect_equiv (permute (B.J.label j)) _ _ (fun _ => rfl)

theorem variance_le {κ : ℝ} (hk : 0 < κ) (hb : B.Admissible) :
    (𝔼 i, 𝔼 σ, B.varianceBill κ i σ) ≤ B.J.width κ * B.Y^2 := by
  rw [B.variance_average]
  exact mul_le_mul_of_nonneg_left hb (B.J.width_pos κ hk).le

theorem average_cost {κ : ℝ} (hk : 0 < κ) (hb : B.Admissible) (f : ℕ → ℝ → ℝ)
    (W : Fin B.d → (E →+* ℂ) → ℝ)
    (h : ∀ i σ, W i σ ≤ B.J.archAt κ σ + B.J.width κ * f B.J.N B.Y +
      (B.varianceBill κ i σ - B.J.width κ * B.Y^2) * (2*(B.Y+1)^2)⁻¹) :
    B.ω * (∑ i, 𝔼 σ, W i σ) ≤ B.cost κ f := by
  let : NeZero B.d := ⟨B.pos.ne'⟩
  have hω : 0 ≤ B.ω := by rw [← B.mass 0]; exact measureReal_nonneg
  have hv := expect_le_expect (s := univ) fun i _ =>
    expect_le_expect (s := univ) fun σ _ => h i σ
  simp only [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,
    ← Finset.expect_mul] at hv
  have he : (𝔼 i, 𝔼 σ, W i σ) ≤ B.J.arch κ + B.J.width κ * f B.J.N B.Y :=
    hv.trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (B.variance_le hk hb)) (by positivity)))
  unfold cost
  rw [← Fintype.card_mul_expect,Fintype.card_fin,← mul_assoc]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg hω (Nat.cast_nonneg _))

/-- A.7 at Z=Y+1, before averaging. The shifted pivots are those of
    the signed interval construction. The cost of the shift is derived
    from the mixed log identity and the trace inequality. -/
structure Local (κ : ℝ) (i : Fin B.d) (σ : E →+* ℂ) (W : ℝ) where
  data : Spacing.Data (B.J.m κ) (B.J.width κ) (log (B.Y+2))
  tr : ℝ
  trace : tr ≤ 2 * ∑ j, data.pivot j
  price : W ≤ B.J.archAt κ σ + B.J.width κ * (log (B.Y+1) - 1/2) +
    B.varianceBill κ i σ / (2*(B.Y+1)^2) + data.loss + tr / (2*(B.Y+1)^2)

theorem local_le {κ : ℝ} (hk : 0 < κ) {i : Fin B.d} {σ : E →+* ℂ} {W : ℝ}
    (H : B.Local κ i σ W) :
    W ≤ B.J.archAt κ σ + B.J.width κ * Spacing.loose B.J.N B.Y +
      (B.varianceBill κ i σ - B.J.width κ * B.Y^2) * (2*(B.Y+1)^2)⁻¹ := by
  have hy := B.nonneg
  have hw := B.J.width_pos κ hk
  have hl : 0 < log (B.Y+2) := log_pos (by linarith)
  have hd := H.data.loss_le hw hl (fun j => (B.J.m_pos hk j).le)
  have ht := H.trace.trans (mul_le_mul_of_nonneg_left
    (H.data.trace_le hw hl (fun j => (B.J.m_pos hk j).le) rfl) (by norm_num))
  have hq : B.J.width κ * B.Y^2 / (2*(B.Y+1)^2) ≤ B.J.width κ / 2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*(B.Y+1)^2)]
    calc
      _ ≤ B.J.width κ * (B.Y+1)^2 := mul_le_mul_of_nonneg_left (by nlinarith) hw.le
      _ = _ := by ring
  refine H.price.trans ((add_le_add (add_le_add le_rfl hd)
    (div_le_div_of_nonneg_right ht (by positivity))).trans ?_)
  unfold Spacing.loose
  dsimp only
  simp only [div_eq_mul_inv,mul_inv_rev] at hq ⊢
  linarith only [hq]

theorem spaced_cost {κ : ℝ} (hk : 0 < κ) (hb : B.Admissible)
    (W : Fin B.d → (E →+* ℂ) → ℝ) (h : ∀ i σ, B.Local κ i σ (W i σ)) :
    B.ω * (∑ i, 𝔼 σ, W i σ) ≤ B.cost κ Spacing.loose :=
  B.average_cost hk hb _ W fun i σ => B.local_le hk (h i σ)

end Batch
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.Spacing.Data.loss_le
#print axioms Erdos137.Relative.Joint.Spacing.Data.trace_le
#print axioms Erdos137.Relative.Joint.Batch.variance_average
#print axioms Erdos137.Relative.Joint.Batch.spaced_cost

namespace Erdos137.Relative.Joint.Spacing
open Finset Real Erdos137.Trace
open scoped Classical

variable {N : ℕ} {m : Fin N → ℝ}

structure Lines (m : Fin N → ℝ) where
  a : Fin N → ℝ
  b : Fin N → ℝ
  width : ∀ i, b i - a i = m i
  positive : ∀ i, 0 < m i
  pairs : Fin N → Finset (Fin N)
  ordered : ∀ i j, j ∈ pairs i → b i ≤ a j

namespace Lines
variable (D : Lines m)

def before (i : Fin N) := univ.filter (fun j => D.a j < D.a i)
def index (i : Fin N) := (D.before i).card

theorem index_le (i : Fin N) : D.index i ≤ N :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem inc (i j : Fin N) (h : j ∈ D.pairs i) : D.index i < D.index j := by
  have hp : D.a i < D.b i := sub_pos.mp (by rw [D.width]; exact D.positive i)
  have ha := hp.trans_le (D.ordered i j h)
  apply Finset.card_lt_card
  refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans ha⟩,?_⟩
  intro he
  exact lt_irrefl _ (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ i,ha⟩))).2

def moved (d : ℝ) (i : Fin N) := (D.index i : ℝ) * d
def start (d : ℝ) (i : Fin N) := D.a i + D.moved d i
def finish (d : ℝ) (i : Fin N) := D.b i + D.moved d i

theorem moved_width (d : ℝ) (i : Fin N) :
    D.finish d i - D.start d i = m i := by
  rw [finish,start,add_sub_add_right_eq_sub,D.width]

theorem gap {d : ℝ} (hd : 0 < d) (i j : Fin N) (h : j ∈ D.pairs i) :
    d ≤ D.start d j - D.finish d i := by
  have h₁ : (D.index i : ℝ) + 1 ≤ D.index j := by
    exact_mod_cast Nat.succ_le_of_lt (D.inc i j h)
  unfold start finish moved
  linarith only [D.ordered i j h,mul_le_mul_of_nonneg_right h₁ hd.le]

def spacing (r L : ℝ) (hr : 0 < r) (hl : 0 < L) : Data m r L where
  pairs := D.pairs
  a := D.a
  b := D.b
  width := D.width
  order := D.ordered
  steps i j := D.index j - D.index i
  small i j _ := (Nat.sub_le ..).trans (D.index_le j)
  factors i := D.pairs i ∪ univ.filter fun j => i ∈ D.pairs j
  dist i j :=
    if j ∈ D.pairs i then D.start (r/L) j - D.finish (r/L) i
    else D.finish (r/L) i - D.finish (r/L) j
  spaced i j hij := by
    split
    · next h => exact D.gap (div_pos hr hl) i j h
    · next h =>
      have hg := D.gap (div_pos hr hl) j i (mem_filter.mp ((mem_union.mp hij).resolve_left h)).2
      linarith only [hg,D.positive i,D.moved_width (r/L) i]

variable {r L : ℝ} (hr : 0 < r) (hl : 0 < L)

theorem shift_eq {i j : Fin N} (h : j ∈ D.pairs i) :
    (D.spacing r L hr hl).shift i j = D.moved (r/L) j - D.moved (r/L) i := by
  change ((D.index j - D.index i : ℕ) : ℝ) * (r/L) = _
  rw [Nat.cast_sub (D.inc i j h).le,sub_mul]
  rfl

/-- Exact identity in the pivot computation. The four coefficients
    remain the original endpoints when the log distances move. -/
theorem interaction {i j : Fin N} (h : j ∈ D.pairs i) :
    let x := D.start (r/L)
    let y := D.finish (r/L)
    D.b i * log ((y j-y i)/(x j-y i)) + D.b j * log ((y j-x i)/(y j-y i)) -
      D.a i * log ((y j-x i)/(x j-x i)) - D.a j * log ((x j-x i)/(x j-y i)) =
    mixed (D.a i) (D.b i) (D.a j) (D.b j) ((D.spacing r L hr hl).shift i j) := by
  dsimp only
  have hb : D.finish (r/L) i < D.start (r/L) j :=
    sub_pos.mp ((div_pos hr hl).trans_le (D.gap (div_pos hr hl) i j h))
  have hi : D.start (r/L) i < D.finish (r/L) i :=
    sub_pos.mp (by rw [D.moved_width]; exact D.positive _)
  have hj : D.start (r/L) j < D.finish (r/L) j :=
    sub_pos.mp (by rw [D.moved_width]; exact D.positive _)
  have h₁ := (sub_pos.mpr (hb.trans hj)).ne'
  have h₂ := (sub_pos.mpr hb).ne'
  have h₃ := (sub_pos.mpr ((hi.trans hb).trans hj)).ne'
  have h₄ := (sub_pos.mpr (hi.trans hb)).ne'
  rw [log_div h₁ h₂,log_div h₃ h₁,log_div h₃ h₄,log_div h₄ h₂,
    mixed,D.shift_eq hr hl h]
  unfold start finish
  ring_nf

end Lines
end Erdos137.Relative.Joint.Spacing
#print axioms Erdos137.Relative.Joint.Spacing.Lines.spacing
#print axioms Erdos137.Relative.Joint.Spacing.Lines.interaction

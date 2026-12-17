import GeomSpacing
import UpLoose

/- At each archimedean place use the same orientation on an entire label.
   Distinct conjugate labels acquire opposite orientations. The resulting
   signed sum counts every interacting pair once, including touching ends. -/
noncomputable section
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Finset NumberField Erdos137.Trace Real
open scoped Classical BigOperators ComplexConjugate

variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}

namespace Pieces
variable (J : Pieces E) (κ : ℝ) (σ : E →+* ℂ)

def related (i j : Fin J.N) : Prop :=
  J.label i = J.label j ∨ ∀ x, σ (J.label i x) = conj (σ (J.label j x))

theorem flip {i j : Fin J.N} (h : J.related σ i j) : J.related σ j i := by
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr fun x => by rw [h x]; simp

def positive (i : Fin J.N) : Prop :=
  let e := Fintype.equivFin (E →+* ℂ)
  let τ := Batch.permute (J.label i) σ
  e τ < e (ComplexEmbedding.conjugate τ)

theorem opposite {i j : Fin J.N} (hne : J.label i ≠ J.label j)
    (h : ∀ x, σ (J.label i x) = conj (σ (J.label j x))) :
    J.positive σ i ↔ ¬ J.positive σ j := by
  let e := Fintype.equivFin (E →+* ℂ)
  let u := Batch.permute (J.label i) σ
  let v := Batch.permute (J.label j) σ
  have hu : ComplexEmbedding.conjugate u = v := by
    ext x
    change conj (σ (J.label i x)) = σ (J.label j x)
    rw [h x]; simp
  have hv : ComplexEmbedding.conjugate v = u := by
    exact RingHom.ext fun x => (h x).symm
  have huv : e u ≠ e v := by
    intro he
    apply hne
    ext x
    exact σ.injective (DFunLike.congr_fun (e.injective he) x)
  change e u < e (ComplexEmbedding.conjugate u) ↔ ¬ e v < e (ComplexEmbedding.conjugate v)
  rw [hu,hv,not_lt,lt_iff_le_and_ne]
  simp [huv]

def leftEnd (i : Fin J.N) := if J.positive σ i then J.q κ i else -J.p κ i
def rightEnd (i : Fin J.N) := if J.positive σ i then J.p κ i else -J.q κ i

variable {κ} (hk : 0 < κ)
def lines (hk : 0 < κ) : Spacing.Lines (J.m κ) where
  a := J.leftEnd κ σ
  b := J.rightEnd κ σ
  width i := by unfold rightEnd leftEnd m; split <;> ring
  positive := J.m_pos hk
  pairs i := univ.filter fun j => J.related σ i j ∧ J.rightEnd κ σ i ≤ J.leftEnd κ σ j
  ordered _ _ h := (mem_filter.mp h).2.2

variable (κ)
def interaction (i j : Fin J.N) :=
  if J.related σ i j ∧ J.rightEnd κ σ i ≤ J.leftEnd κ σ j then
    gapCost (J.leftEnd κ σ i) (J.rightEnd κ σ i) (J.leftEnd κ σ j) (J.rightEnd κ σ j)
  else 0

variable {κ}

theorem line_width (hk : 0 < κ) (i : Fin J.N) : J.leftEnd κ σ i < J.rightEnd κ σ i :=
  sub_pos.mp (((J.lines σ hk).width i).symm ▸ J.m_pos hk i :
    0 < (J.lines σ hk).b i - (J.lines σ hk).a i)

theorem oriented (hk : 0 < κ) {i j : Fin J.N} (h : J.related σ i j)
    (ho : J.rightEnd κ σ i ≤ J.leftEnd κ σ j) :
    J.interaction κ σ i j + J.interaction κ σ j i =
    gapCost (J.leftEnd κ σ i) (J.rightEnd κ σ i) (J.leftEnd κ σ j) (J.rightEnd κ σ j) := by
  have hn := not_le.mpr (((J.line_width σ hk i).trans_le ho).trans (J.line_width σ hk j))
  simp [interaction,h,ho,hn]

private theorem reflectGap (a b c d : ℝ) :
    gapCost (-d) (-c) (-b) (-a) = gapCost a b c d := by
  unfold gapCost
  ring_nf

private theorem reflectSum (a b c d : ℝ) :
    gapCost (-b) (-a) c d = plusCost a b c d := by
  unfold gapCost plusCost
  ring_nf

private theorem reflectSum' (a b c d : ℝ) :
    gapCost (-d) (-c) a b = plusCost a b c d := by
  unfold gapCost plusCost
  ring_nf

theorem same (hk : 0 < κ) {i j : Fin J.N} (h : J.label i = J.label j)
    (hd : J.p κ i ≤ J.q κ j) :
    J.interaction κ σ i j + J.interaction κ σ j i =
      gapCost (J.q κ i) (J.p κ i) (J.q κ j) (J.p κ j) := by
  have he : J.positive σ i ↔ J.positive σ j := by unfold positive; rw [h]
  by_cases hs : J.positive σ j
  · have ho : J.rightEnd κ σ i ≤ J.leftEnd κ σ j := by
      simpa [rightEnd,leftEnd,he,hs] using hd
    rw [J.oriented σ hk (Or.inl h) ho]
    simp [leftEnd,rightEnd,he,hs]
  · have ho : J.rightEnd κ σ j ≤ J.leftEnd κ σ i := by
      simpa [rightEnd,leftEnd,he,hs] using hd
    rw [add_comm,J.oriented σ hk (Or.inl h.symm) ho]
    simp [leftEnd,rightEnd,he,hs,reflectGap]

theorem pair (hk : 0 < κ) {i j : Fin J.N} (lt : i < j) :
    J.crossed κ σ i j = J.interaction κ σ i j + J.interaction κ σ j i := by
  unfold crossed
  by_cases h : J.label i = J.label j
  · rw [ite_eq_left h]
    split
    · next hd => exact (J.same σ hk h hd).symm
    · next hd =>
      have hv : J.p κ j ≤ J.q κ i := by
        rcases J.apart i j lt h with hij|hji
        · exact div_le_div_of_nonneg_left hk.le (J.band i).hi_pos hij
        · exact (hd (div_le_div_of_nonneg_left hk.le (J.band j).hi_pos hji)).elim
      rw [add_comm,J.same σ hk h.symm hv]
  rw [ite_eq_right h]
  split
  · next hc =>
    have he := J.opposite σ h hc
    have hi : 0 < J.q κ i := div_pos hk (J.band i).hi_pos
    have hj : 0 < J.q κ j := div_pos hk (J.band j).hi_pos
    by_cases hs : J.positive σ j
    · have ho : J.rightEnd κ σ i ≤ J.leftEnd κ σ j := by
        simp only [rightEnd,leftEnd,he,hs,not_true_eq_false,ite_false,ite_true]
        linarith
      rw [J.oriented σ hk (Or.inr hc) ho]
      simp [leftEnd,rightEnd,he,hs,reflectSum]
    · have ho : J.rightEnd κ σ j ≤ J.leftEnd κ σ i := by
        simp only [rightEnd,leftEnd,he,hs,not_false_eq_true,ite_false,ite_true]
        linarith
      rw [add_comm,J.oriented σ hk (J.flip σ (Or.inr hc)) ho]
      simp [leftEnd,rightEnd,he,hs,reflectSum']
  · next hc =>
    have hn : ¬ J.related σ i j := not_or.mpr ⟨h,hc⟩
    have hn' : ¬ J.related σ j i := fun he => hn (J.flip σ he)
    simp [interaction,hn,hn']

end Pieces
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.Pieces.pair
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Finset NumberField Erdos137.Trace Real
open scoped Classical BigOperators ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}

namespace Pieces
variable (J : Pieces E) (σ : E →+* ℂ) {κ : ℝ}

theorem paired (hk : 0 < κ) :
    (∑ i, ∑ j ∈ Ioi i, J.crossed κ σ i j) =
    ∑ i, ∑ j ∈ (J.lines σ hk).pairs i, gapCost
      ((J.lines σ hk).a i) ((J.lines σ hk).b i)
      ((J.lines σ hk).a j) ((J.lines σ hk).b j) := by
  let c := J.interaction κ σ
  have h0 (i) : c i i = 0 := by
    simp [c,interaction,not_le.mpr (J.line_width σ hk i)]
  calc
    _ = ∑ i, ∑ j ∈ Ioi i, (c i j + c j i) :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ hj => J.pair σ hk (mem_Ioi.mp hj)
    _ = (∑ i, ∑ j, if i < j then c i j else 0) +
        (∑ i, ∑ j, if i < j then c j i else 0) := by
      have hf (i : Fin J.N) : Ioi i = univ.filter (i < ·) := by ext; simp
      simp_rw [hf,sum_add_distrib,sum_filter]
    _ = ∑ i, ∑ j, c i j := by
      rw [add_comm,sum_comm,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h|h|h
      · simp [h,h.asymm]
      · subst j; simp [h0]
      · simp [h,h.asymm]
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      dsimp only [lines]
      rw [sum_filter]
      rfl

def shifted (hk : 0 < κ) {L : ℝ} (hl : 0 < L) :=
  (J.lines σ hk).spacing (J.width κ) L (J.width_pos κ hk) hl

end Pieces

namespace Spacing.Data
variable {N : ℕ} {m : Fin N → ℝ} {r L : ℝ} (D : Data m r L)

def kernel :=
  ∑ i, ∑ j ∈ D.pairs i, mixed (D.a i) (D.b i) (D.a j) (D.b j) (D.shift i j)

theorem difference :
    D.loss = ((∑ i, ∑ j ∈ D.pairs i, gapCost (D.a i) (D.b i) (D.a j) (D.b j))
      - D.kernel)/2 := by
  unfold loss kernel
  simp_rw [← Finset.sum_div,sum_sub_distrib]

end Spacing.Data

namespace Pieces
variable (J : Pieces E) (σ : E →+* ℂ) {κ L : ℝ}

theorem shifted_eq (hk : 0 < κ) (hl : 0 < L) :
    J.archAt κ σ + (J.shifted σ hk hl).loss =
      ((∑ i, J.diag κ i) - (J.shifted σ hk hl).kernel)/2 := by
  rw [archAt,Spacing.Data.difference,J.paired σ hk]
  dsimp only [shifted,Spacing.Lines.spacing]
  ring

end Pieces

namespace Batch
variable [Finite X] (B : Batch E A) {κ : ℝ}

omit [Finite X] in
theorem log_pos : 0 < Real.log (B.Y+2) := Real.log_pos (by linarith [B.nonneg])

def moved (hk : 0 < κ) (σ : E →+* ℂ) := B.J.shifted σ hk B.log_pos

def shiftedPrice (hk : 0 < κ) (i : Fin B.d) (σ : E →+* ℂ) :=
  ((∑ j, B.J.diag κ j) - (B.moved hk σ).kernel)/2 +
  B.J.width κ * (log (B.Y+1) - 1/2) +
  (B.varianceBill κ i σ + 2 * ∑ j, (B.moved hk σ).pivot j) / (2*(B.Y+1)^2)

theorem shifted_cost (hk : 0 < κ) (hb : B.Admissible) :
    B.ω * (∑ i, 𝔼 σ, B.shiftedPrice hk i σ) ≤ B.cost κ Erdos137.Up.loose := by
  apply B.spaced_cost hk hb
  intro i σ
  refine ⟨B.moved hk σ,2 * ∑ j, (B.moved hk σ).pivot j,le_rfl,?_⟩
  rw [shiftedPrice,moved,← B.J.shifted_eq σ hk B.log_pos]
  exact le_of_eq (by ring)

end Batch
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.Pieces.paired
#print axioms Erdos137.Relative.Joint.Pieces.shifted_eq
#print axioms Erdos137.Relative.Joint.Batch.shifted_cost


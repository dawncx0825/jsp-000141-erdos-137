import GeomRealPrice
import GeomNodeScore

/- No additional ordering hypothesis on ties is needed in the
   application. Nonzero off-diagonal entries lie on pieces of one
   label, with strict order at both original endpoints. -/
noncomputable section
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Finset NumberField Real Matrix Hermite
open scoped Classical Matrix BigOperators ComplexConjugate
variable {E : Type} [Field E] [NumberField E]

namespace Pieces
variable (J : Pieces E) (σ : E →+* ℂ) {κ d : ℝ}

theorem upper_support (hk : 0 < κ) (hd : 0 < d) {i j : Fin J.N} (hne : i ≠ j)
    (h : (J.split σ hk hd).U i j ≠ 0) : J.p κ j ≤ J.q κ i := by
  let P := (J.classes σ hk).endpoint hd
  change (if J.positive σ i ↔ J.positive σ j then
    if J.positive σ i then P.mirror.back i j else P.back i j else 0) ≠ 0 at h
  split_ifs at h with hs hi
  · have hj := hs.mp hi
    have ho := P.next_iff.mp ((P.mirror.back_support h).resolve_left hne)
    rw [Spacing.Lines.Classes.later] at ho
    have hr : J.rightEnd κ σ j ≤ J.leftEnd κ σ i := (J.lines σ hk).ordered j i ho
    simpa [rightEnd,leftEnd,hi,hj] using hr
  · have hj := mt hs.mpr hi
    have ho := (P.back_support h).resolve_left hne
    rw [Spacing.Lines.Classes.later] at ho
    have hr : J.rightEnd κ σ i ≤ J.leftEnd κ σ j := (J.lines σ hk).ordered i j ho
    simpa [rightEnd,leftEnd,hi,hj] using hr
  · exact (h rfl).elim

theorem lower_support (hk : 0 < κ) (hd : 0 < d) {i j : Fin J.N} (hne : i ≠ j)
    (h : (J.split σ hk hd).L j i ≠ 0) : J.p κ j ≤ J.q κ i := by
  let P := (J.classes σ hk).endpoint hd
  change (if J.positive σ j ↔ J.positive σ i then
    if J.positive σ j then P.factor j i else P.mirror.factor j i else 0) ≠ 0 at h
  split_ifs at h with hs hj
  · have hi := hs.mp hj
    have ho := (P.factor_support h).resolve_left hne.symm
    rw [Spacing.Lines.Classes.later] at ho
    have hr : J.rightEnd κ σ j ≤ J.leftEnd κ σ i := (J.lines σ hk).ordered j i ho
    simpa [rightEnd,leftEnd,hi,hj] using hr
  · have hi := mt hs.mpr hj
    have ho := P.next_iff.mp ((P.mirror.factor_support h).resolve_left hne.symm)
    rw [Spacing.Lines.Classes.later] at ho
    have hr : J.rightEnd κ σ i ≤ J.leftEnd κ σ j := (J.lines σ hk).ordered i j ho
    simpa [rightEnd,leftEnd,hi,hj] using hr
  · exact (h rfl).elim

theorem band_order (hk : 0 < κ) {i j : Fin J.N} (h : J.p κ j ≤ J.q κ i) :
    (J.band i).hi ≤ (J.band j).lo := by
  by_contra! hn
  exact h.not_gt (div_lt_div_of_pos_left hk (J.band j).pos hn)

variable {α : Type} [Fintype α]

def tri (hk : 0 < κ) (hd : 0 < d) {z : ℝ} (hz : 0 < z)
    (w : α → ℝ) (coord : Fin J.N → α) (g : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hg : 0 ≤ g) (hl : ∀ i, g ≤ w (coord i))
    (hs : ∀ i j, (J.band i).hi ≤ (J.band j).lo → w (coord i) + g ≤ w (coord j)) :
    Node.Tri w
      (fun i j => (z:ℂ) * ((J.split σ hk hd).U i j : ℂ))
      (fun i j => ((J.split σ hk hd).L i j : ℂ) / (z:ℂ)) where
  coord := coord
  factor i := (((J.split σ hk hd).U i i : ℂ) * ((J.split σ hk hd).L i i : ℂ))⁻¹
  gain := g
  nonneg := hw
  gain_pos := hg
  large := hl
  upper i j h hn := hs i j (J.band_order hk (J.upper_support σ hk hd hn
    (fun e => h (by simp [e]))))
  lower j i h hn := hs i j (J.band_order hk (J.lower_support σ hk hd hn
    (fun e => h (by simp [e]))))
  diag i := by
    rw [J.L_eq σ hk hd i,J.U_eq σ hk hd i]
    rcases J.diagonals σ hk hd i with ⟨hl',hu'⟩
    have h₁ := Complex.ofReal_ne_zero.mpr hl'.ne'
    have h₂ := Complex.ofReal_ne_zero.mpr hu'.ne'
    have h₃ := Complex.ofReal_ne_zero.mpr hz.ne'
    field_simp

end Pieces
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.Pieces.tri

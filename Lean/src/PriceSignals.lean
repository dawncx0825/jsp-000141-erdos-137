import PriceLeafAll
import UpSignals
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up
open Erdos137.Relative.Joint Erdos137.Up.Calendar
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
  [IsGalois ℚ E] [Algebra K E] [IsGalois ℚ K] {M X Z : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {P : Prism v.resPrime E} (hP : P.Lifts)
  {I : Type} [Fintype I] {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)

omit [Fintype I] in
theorem leaf_low (hz : ∀ i σ u, 0 < u → u < 1 → (V i σ).eval u = 0)
    (i : I) (l : Parts X Z) (σ : Gal(E/ℚ)) (u : ℝ) (hh : 0 < u) (he : u < 1) :
    ((D i).V l σ).eval u = 0 := by
  have hp j (_ : j ∈ univ) : 0 ≤ ((D i).V j σ).eval u := by
    rcases (D i).bit j σ u hh with h|h <;> simp [h]
  exact le_antisymm ((single_le_sum hp (mem_univ l)).trans_eq
    (((D i).exactSum σ u).trans (hz i σ u hh he))) (hp _ (mem_univ _))

def baseWindows {G : ℕ} (S : Signals I E X Z G) (H : ℝ) :=
  leafPool A.m (cells hζ V fee D) factor factor_pos S.hk S.C H

theorem scheduled_split [IsTotallyComplex E] {G : ℕ} (S : Signals I E X Z G)
    (aux : Test E S.env) (s : ℝ) :
    let T := S.scheduledPlan hζ V U fee D A aux
    T.test.scale s = T.rest.scale s + baseWindows hζ V U fee D A S (s*S.H) := by
  simp only [Signals.scheduledPlan,nowPlan,pool_eq,map_add,scale_leafPool,baseWindows]

set_option maxHeartbeats 1600000 in
include hm hg hu hP in
theorem base_windows_ub (hz : ∀ i σ u, 0 < u → u < 1 → (V i σ).eval u = 0) :
    ∃ u : ℝ, 0 ≤ u ∧ ∀ {G : ℕ} (S : Signals I E X Z G) (H : ℝ), u ≤ H →
      WarmUB v S.κ (baseWindows hζ V U fee D A S H) 0
        (∑ j, S.ω j * batch G * ((packet hζ 1 t (cells hζ V fee D j)).B * H -
          atPlace hζ 1 t (cells hζ V fee D j) v.mathlib / factor j)) := by
  choose u hp h using fun i l => leaf_cost hζ hm hg hu v hP A.m ((D i).V l) (A.bits i l)
    ((D i).bit l) (leaf_low hζ V fee D hz i l)
  have hn (a : I × Parts X Z) (_ : a ∈ univ) := div_nonneg (hp a.1 a.2) (portion_pos a.2).le
  refine ⟨_,sum_nonneg hn,?_⟩
  intro G S H hH
  have he (i l) : u i l ≤ portion l * H :=
    (div_le_iff₀' (portion_pos l)).mp ((single_le_sum hn (mem_univ (i,l))).trans hH)
  have hh := WarmUB.sum (S:=univ) (fun j : MarkIndex S.J I X Z => fun _ => WarmUB.sum (S:=univ)
    (fun k _ => h j.2.1 j.2.2 S.hk (portion_pos _) H (he _ _) ((S.C j).typed k)))
  simp only [Current.mass,sum_const_zero,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  simp only [baseWindows,leafPool,cells,Up.factor,mul_assoc,mul_comm] at hh ⊢
  exact hh
end
end Erdos137.Price
#print axioms Erdos137.Price.base_windows_ub
#print axioms Erdos137.Price.scheduled_split

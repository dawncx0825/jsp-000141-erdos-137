import UpChebPriceAtlas
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open Erdos137.PrimeSplit Erdos137.Scalar.Frame.Cold.Prior
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
  (B : Signals I E X Z G)
variable [IsGalois ℚ E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
  {v : FinPlace E} {s : ℝ}
variable {B} {ι : Type} (a : ι → Track E B.env) (o : Finset ι)
  (x : ↥o → Historic B)
  (hm : ∀ i : ↥o, (x i).matchesOld (a i))

include hm in
set_option maxHeartbeats 1500000 in
theorem old_collection (lower : Lower E) (hu : v.abv (discr E) = 1) (hh : 0 ≤ s * B.H)
    (ht : ∀ i, log v.resPrime.val ≤ v.resPrime.val * Up.factor (x i).j * (s*B.H))
    {f : ↥o → ℝ} (he : ∀ i, earnsOn A.m (cells hζ V fee D (x i).j) (x i).σ v (x i).d (f i)) :
    WarmUB v B.κ ((archived a o).scale s)
      (baseWindows hζ V U fee D A B (s*B.H))
      (s * archivedCost a o - ∑ i, (x i).profit (f i)) := by
  intro L
  rw [archived,archivedCost,← Finset.sum_attach,← Finset.sum_attach o
    (fun i => (a i).sector.mass * (a i).height * (a i).band.len),map_sum,
    ← Finset.univ_eq_attach,Test.read_sum,mul_sum,← sum_sub_distrib,map_sum]
  have hb := Read.ub_finset_sup (d:=univ) fun i _ =>
    Historic.local_cost hζ V U fee D A (x i) (a i) (hm i) lower hu hh (ht i) (he i) L
  exact hb.mono le_rfl (Finset.sup_le fun _ _ => le_rfl)

def oldYield (ε : ℝ) :=
  ∑ i : ↥o, (x i).profit ((((packet hζ 1 t (cells hζ V fee D (x i).j)).R /
    Fintype.card Gal(E/ℚ)) - ε) * (x i).d.len)

theorem old_income {T : Finset (FinPlace E)} {ε : ℝ}
    (hT : ∀ i, covered T t (x i).d)
    (he : ∀ i, returns A.m (cells hζ V fee D (x i).j) (x i).σ
      ((packet hζ 1 t (cells hζ V fee D (x i).j)).R / Fintype.card Gal(E/ℚ) - ε) (x i).d) :
    ∃ f : ↥o → FinPlace E → ℝ,
      (∀ i v, earnsOn A.m (cells hζ V fee D (x i).j) (x i).σ v (x i).d (f i v)) ∧
      oldYield hζ V fee D o x ε ≤ Up.weighted T (fun v => ∑ i, (x i).profit (f i v)) := by
  choose f hf h using fun i => he i T (hT i)
  refine ⟨f,hf,?_⟩
  unfold oldYield Up.weighted
  simp only [mul_sum]
  rw [sum_comm (s:=T)]
  refine sum_le_sum fun i _ => ?_
  have hp := ((B.C (x i).j).I (x i).k).mass_pos.le
  rw [(B.C _).mass] at hp
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h i)
    (factor_pos (x i).j).le) hp).trans_eq ?_
  rw [Up.weighted,sum_div,mul_sum]
  exact sum_congr rfl fun v _ => by unfold Historic.profit; ring

end
end Erdos137.Price
#print axioms Erdos137.Price.old_collection
#print axioms Erdos137.Price.old_income

import PricePriorEdge
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
  (B : Signals I E X Z G) {e : ℝ} {H : B.J × I → ℝ} {f : Parts X Z → Sector}
  {J : Sector} (F : Group B e H f J) (Y : Stage E F.work.env) (hY : Y.Flat)
variable [IsGalois ℚ E] [IsTotallyComplex E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)

def edgeBill :=
  ∑ j : MarkIndex B.J I X Z, B.ω j * batch G *
    (Fintype.card (A.m.Marked (cells hζ V fee D j)) * (2 * eps G * B.H))

def edges := (B.scheduledPlan hζ V U fee D A 0).rest

omit [IsTotallyComplex E] in
theorem rest_edges (R : Test E B.env) :
    (B.scheduledPlan hζ V U fee D A R).rest = R + edges B hζ V U fee D A := by
  simp only [edges,Signals.scheduledPlan,nowPlan,pool,catalog,zero_add]

theorem test_edges (R : Test E B.env) :
    (B.scheduledPlan hζ V U fee D A R).test =
      R + edges B hζ V U fee D A + baseWindows hζ V U fee D A B B.H := by
  have h := scheduled_split hζ V U fee D A B R 1
  simpa only [Test.scale_one,one_mul,rest_edges] using h

set_option maxHeartbeats 1500000 in
omit [IsTotallyComplex E] in
theorem cold_edges (v : FinPlace E) (hh : 0 ≤ B.H) :
    WarmUB v 0 (edges B hζ V U fee D A) 0 (edgeBill B hζ V U fee D A) := by
  let W : MarkIndex B.J I X Z → Actual E := cells hζ V fee D
  let b (i : MarkIndex B.J I X Z) := B.ω i * batch G *
      (Fintype.card (A.m.Marked (W i)) * (2 * eps G * B.H))
  let J := groups A.m W Up.factor B.C B.H factor_pos B.hk (batch_pos G)
    (Y:=fun x => B.Y x.1 x.2.1 x.2.2) (fun x => B.nonneg _ _ _)
  have h := WarmUB.sum (S:=univ) (fun i _ => cold_edge v (J i) G hh (fun _ _ => rfl))
  rw [sum_const_zero] at h
  have he := Fintype.sum_subtype_add_sum_subtype (live A.m W) b
  have hz (i : {i // ¬ live A.m W i}) : b i.val = 0 := by
    unfold b
    rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp i.property),Nat.cast_zero,zero_mul,mul_zero]
  rw [sum_eq_zero (fun i _ => hz i),add_zero] at he
  change WarmUB v 0 (0 + ∑ i, edgeTest (J i) (pad G)) 0 (∑ i,b i)
  rw [zero_add,← he]
  exact h

end
end Erdos137.Price
#print axioms Erdos137.Price.cold_edges

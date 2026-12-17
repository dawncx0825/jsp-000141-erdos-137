import PricePriorTrimGain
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

abbrev Nominal := Σ j : MarkIndex B.J I X Z, Fin (batch G) × A.m.Marked (cells hζ V fee D j)
def nominalBand (j : MarkIndex B.J I X Z)
    (l : A.m.Marked (cells hζ V fee D j)) :=
  (A.m.band l.2.val).scale (Up.factor j * B.κ) (mul_pos (factor_pos j) B.hk)

def nominalPrice (x : Nominal B hζ V U fee D A) :=
  B.ω x.1 * B.H * (nominalBand B hζ V U fee D A x.1 x.2.2).len

omit [IsTotallyComplex E] in
theorem nominal_total :
    ∑ x, nominalPrice B hζ V U fee D A x = markerBudget hζ V fee D B := by
  rw [Fintype.sum_sigma,markerBudget]
  refine sum_congr rfl fun j _ => ?_
  have hh : (∑ l, (nominalBand B hζ V U fee D A j l).len) =
      (packet hζ 1 t (cells hζ V fee D j)).B := by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (A.m.active_log hζ (cells hζ V fee D j) (A.bits j.2.1 j.2.2)
      ((D j.2.1).bit j.2.2) _ (mul_pos (factor_pos j) B.hk))
    refine sum_congr rfl fun σ _ => ?_
    exact (Finset.sum_subtype (A.m.active (cells hζ V fee D j) σ) (fun _ => Iff.rfl)
      (fun i => ((A.m.band i).scale _ (mul_pos (factor_pos j) B.hk)).len)).symm
  rw [Fintype.sum_prod_type]
  simp only [nominalPrice,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,← mul_sum,hh]
  ring

def Matches (a : Prior.Track E B.env) (x : Nominal B hζ V U fee D A) : Prop :=
  a.height = B.H ∧ a.sector = (B.C x.1).I x.2.1 ∧
    a.x = (fun y => x.2.2.1 • (B.C x.1).signal x.2.1 y) ∧
    a.band = nominalBand B hζ V U fee D A x.1 x.2.2

omit [IsTotallyComplex E] in
theorem matches_inside {a : Prior.Track E B.env} {x : Nominal B hζ V U fee D A}
    (h : Matches B hζ V U fee D A a x) : Inside B hζ V U fee D A a := by
  refine ⟨h.1.le,x.1,x.2.1,x.2.2.1,h.2.1,h.2.2.1,fun z hz => ?_⟩
  rw [h.2.2.2] at hz
  exact ⟨_,x.2.2.2.property,hz⟩

end
end Erdos137.Price
#print axioms Erdos137.Price.nominal_total
#print axioms Erdos137.Price.matches_inside

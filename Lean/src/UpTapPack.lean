import UpTapSupply
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}

open Erdos137.Relative.Joint
variable {X : Type} {A : Env X} {ι : Type} [Fintype ι]

variable (Y : ι → Rows K A)

def pack : Rows K A :=
  let e := (Fintype.equivFin (Σ h, Fin (Y h).count)).symm
  { count := Fintype.card (Σ h, Fin (Y h).count)
    W := fun i => (Y (e i).1).W (e i).2
    D := fun i => (Y (e i).1).D (e i).2
    top := fun i => (Y (e i).1).top (e i).2 }

theorem pack_test (hk : 0 < κ) :
    (pack Y).test hk = ∑ h, (Y h).test hk := by
  unfold Rows.test pack
  simp only
  rw [← Equiv.sum_comp (Fintype.equivFin (Σ h, Fin (Y h).count))]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun h _ => sum_congr rfl fun j _ => ?_
  rw [Equiv.symm_apply_apply]

theorem pack_card : (pack Y).count = ∑ h, (Y h).count := by
  simp [pack,Fintype.card_sigma]

theorem pack_band (q : Band → Prop) (h : ∀ j i, q ((Y j).D i)) :
    ∀ i, q ((pack Y).D i) := fun _ => h _ _

theorem pack_short {C : ℝ} (h : ∀ j, (Y j).Short C) : (pack Y).Short C :=
  fun _ => h _ _

variable [Finite X] [Nonempty X]
theorem read_sum_le {f g : ι → Test K A}
    (h : ∀ i, (f i).read L ≤ (g i).read L) :
    (∑ i, f i).read L ≤ (∑ i, g i).read L := by
  rw [Test.read_sum,Test.read_sum]
  exact Finset.sup_mono_fun fun i _ => h i

theorem read_sum_bound {f : ι → Test K A} {g : Test K A}
    (h : ∀ i, (f i).read L ≤ g.read L) : (∑ i, f i).read L ≤ g.read L := by
  rw [Test.read_sum]
  exact Finset.sup_le fun i _ => h i

end
end Erdos137.Taps
#print axioms Erdos137.Taps.pack_test
#print axioms Erdos137.Taps.pack_short
#print axioms Erdos137.Taps.read_sum_le

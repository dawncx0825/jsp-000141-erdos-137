import UpTapValid
import GeomTariffRows
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open Erdos137.Relative Erdos137.Relative.Joint
open scoped Classical
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {X : Type} [Finite X] [Nonempty X] {A : Env X}

theorem Bundle.unweighted (Y : Bundle K I A) (H : Matrix I I (𝓞 K)) (w : I → ℝ)
    (h : ∀ i, w i ≤ 0) : (Y.rotated H w).read L ≤ (Y.taps 0).read L := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ha := hx.assigns
  have hc := (Y.tapped ha 0).mp hx
  simp only [Bundle.rotated,Test.read_sum,World.sees_finset_sup,Test.read_tap,Tap.sees_read,
    ha,true_and,Finset.mem_univ,forall_true_left]
  intro i
  exact World.hasTapMod_pointwise_sum (s:=univ)
    (x:=fun k l z => H i k * Y.values x k l z)
    (fun k _ => ((hc k).mono (by simpa using h i : Y.top + w i ≤ Y.top - 0)).mul_left _)

variable [IsGalois ℚ K] [Profiles] {R : Reading K} {f : ℕ → ℝ → ℝ}
  (M : Markers f R)
  {ι : Type} [Fintype ι] {I' : ι → Type} [∀ i, Fintype (I' i)]
  (Y : ∀ i, Bundle K (I' i) R.env)
  (H : ∀ (_ : FinPlace K) (i : ι), Matrix (I' i) (I' i) (𝓞 K))
  (w : ∀ (_ : FinPlace K) (i : ι), I' i → ℝ)

theorem Family.unweighted (P : WindowPrice.System K) (ha : arranged M Y H w)
    (hv : v ∈ R.S) (h : ∀ i j, w v i j ≤ 0) : R.warm P v ≤ R.cold P := by
  have hn : R.neutral.Pure := by
    rw [ha.1]
    exact (Test.all_add ..).mpr ⟨Rows.pure_group M.G M.pure,Family.pure Y⟩
  refine le_trans ?_ (P.dom v R.κ_pos hn)
  unfold Reading.warm
  refine (P.W_transfer v R.κ_pos).cost_le fun L => ?_
  rw [ha.2 v hv,ha.1,Test.read_add,Test.read_add,taps,Test.read_sum,Test.read_sum]
  exact sup_le_sup le_rfl (Finset.sup_mono_fun fun i _ => (Y i).unweighted _ _ (h i))

end
end Erdos137.Taps
#print axioms Erdos137.Taps.Family.unweighted

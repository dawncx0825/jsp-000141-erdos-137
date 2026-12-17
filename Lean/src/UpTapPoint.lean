import UpTapBounds
import UpTapPrepared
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

open Erdos364.Relative
namespace Family
variable {I' : ι → Type} [∀ i, Fintype (I' i)]
  (Y : ∀ i, Bundle K (I' i) A)
  {n : ℕ} (D' : Gal(K/ℚ) → Fin n → Band)
  (M : ∀ i, Gal(K/ℚ) → Fin n → Matrix (I' i) (I' i) K)
  {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (hk : 0 < κ)

open NeutralSubstitution (cooling denominators)
variable [Finite X] [Nonempty X]

theorem listed (i : ι) (k : I' i) (σ : Gal(K/ℚ)) (j : Fin n) :
    ∃ l, (rows Y D' M hd).D l = D' σ j := by
  let V := fun i => (Y i).star D' (M i) (hd i)
  let e := Fintype.equivFin (Σ i, Fin (V i).count)
  let f := Fintype.equivFin (Gal(K/ℚ) × Fin n × I' i)
  refine ⟨e ⟨i,f (σ,j,k)⟩,?_⟩
  change (V (e.symm (e ⟨i,f (σ,j,k)⟩)).1).D (e.symm (e ⟨i,f (σ,j,k)⟩)).2 = _
  rw [Equiv.symm_apply_apply]
  change D' (f.symm (f (σ,j,k))).1 (f.symm (f (σ,j,k))).2.1 = _
  rw [Equiv.symm_apply_apply]

def point (Y : Bundle K I A) (σ : Gal(K/ℚ)) (D : Band) (U : Matrix I I K)
    (N : Test K A) (r : ℝ) (L : ScaledModel v κ) (hk : 0 < κ) :=
  ∀ (W : World L.series) (x : W.Val (fun _ => X)), W.Sees (N.read L) x →
    ∀ i, realizes W Y.cut (D.scale κ hk) (r*Y.top) (U i) (σ • Y.values x)

theorem scaled_le (N : Test K A) (r : ℝ)
    (h : ∀ i σ j, point (Y i) σ (D' σ j) (M i σ j) N r L hk) :
    (((rows Y D' M hd).test hk).scale r).read L ≤ N.read L := by
  rw [total,map_sum]
  apply read_sum_bound
  intro i
  rw [Bundle.star_eq]
  refine Read.le_iff.mpr fun W x hx => ?_
  simp only [Bundle.tests,map_sum,Test.win,Test.scale_run]
  exact ((Y i).seen _ _ _ _ hx.assigns (r*(Y i).top)).mpr fun σ j => h i σ j W x hx

end Family
end
end Erdos137.Taps
#print axioms Erdos137.Taps.Family.listed
#print axioms Erdos137.Taps.Family.scaled_le

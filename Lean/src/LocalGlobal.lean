import LocalFits
import LocalVolume
import GeomPoint

namespace Erdos137.Relative
open Erdos364 Erdos364.CoverField Erdos364.Stability Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Real
open scoped Classical
noncomputable section

theorem neighbors {a : ℕ} (h : Restricted a) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (hd : p ∣ (a+1-1)*(a+1+1)) : p^2 ∣ (a+1-1)*(a+1+1) := by
  rw [Nat.add_sub_cancel] at hd ⊢
  rcases hp.dvd_mul.mp hd with h'|h'
  · exact dvd_mul_of_dvd_left (h 0 (by decide) p hp h5 h') _
  · exact dvd_mul_of_dvd_right (h 2 (by decide) p hp h5 h') _

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  {n : ℕ} {r : 𝓞 F}

theorem outsideNull (hr : r^2 = 3) (q : E) (i : FinitePlace E → Fin 12)
    (v : FinPlace E) (hv : v.mathlib ∉ represented E n) :
    (mixedFlag n r hr q i v).Null := by
  have hp : v.resPrime.val ∉ Mixed.support n :=
    fun h => hv (mem_biUnion.mpr ⟨_,h,mathlib_above v⟩)
  simp only [Mixed.support,mem_insert,mem_union,not_or] at hp
  have hm : n.factorization v.resPrime.val = 0 :=
    Finsupp.notMem_support_iff.mp hp.2.2.1
  simp [Erdos364.Relative.Flag.Null,mixedFlag,scaleC,scaleD,scaleW,Mixed.proximity,
    Mixed.weakJet,Mixed.jet,Mixed.weight,hm,hp.1,hp.2.1]

theorem finiteFlags (n : ℕ) (hr : r^2 = 3) (q : E) (i : FinitePlace E → Fin 12) :
    {v : FinPlace E | ¬(mixedFlag n r hr q i v).Null}.Finite := by
  refine ((represented E n).finite_toSet.image place).subset ?_
  intro v hv
  exact ⟨v.mathlib,Classical.byContradiction fun h => hv (outsideNull hr q i v h),
    FinitePlace.equivHeightOneSpectrum.apply_symm_apply v⟩

theorem actualFits {K : Type} [Field K] [NumberField K] {a : ℕ} {u ζ I z : K}
    (ha : 1 ≤ a) (h : Restricted a) (hu : u^2=3) (hz : ζ^2-u*ζ+1=0)
    (hi : I^2 = -1) (he : z^12-1=2*I*(a+1:ℕ)*z^6) :
    let q := Orbit.coord u ζ z
    let L := point u q
    ∀ i : FinitePlace L → Fin 12,
      (∀ v, projected (rootAt_sq q hu) (generator u q) (a+1) v (i v)) →
      ∀ (x : Fin 2 → L), x 0 ≠ 0 → x 1 = x 0*generator u q →
      ∀ v, (mixedFlag (a+1) (integralRoot hu) (integralRoot_sq hu)
        (generator u q) i v).Fits (integralRoot hu) v x := by
  intro q L i hf x hx hxq v
  exact mixedFlag_fits (K:=K) (by omega : 1 < a+1) (integralRoot_sq hu) i v (neighbors h)
    hz hi he rfl (hf _) hx hxq

/-- A finite-degree estimate for the two prescribed orders. The trace term W
has to be supplied along with the enlargement and the symmetric degree. -/
def FilteredBound (E : Type) [Field E] [NumberField E] (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (d : ℝ) (m : ℕ) (W : ℝ), 0 < d ∧ 0 < m ∧ W ≤ ε ∧
    d*Scalar.index m*(pivotSum E n - contactSum E n/2 -
      (log 12/2)/4*(∫ t : ℝ, Mixed.profile t ^ 2) - 2*chargeSum E n) ≤
        Scalar.index m*d*(79/50)*Mixed.pointHeight n + Scalar.index m/2*d*Mixed.archIntegral +
          2*d*(m+1)*m^2*W + ε*(2*d)*Scalar.index m

theorem frameOfFiltered (i : FinitePlace E → Fin 12) (hw : WedgeBound n i)
    (h : FilteredBound E n) : (realFrame i hw).WeakComparison :=
  compareOfVolumes i hw (Scalar.quadratic_master _ _ _ _ _ _ _ h)

end
end Erdos137.Relative
#print axioms Erdos137.Relative.finiteFlags
#print axioms Erdos137.Relative.actualFits
#print axioms Erdos137.Relative.frameOfFiltered

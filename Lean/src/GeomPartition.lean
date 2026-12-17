import GeomSelect
import GeomMoments

namespace Erdos137.Relative
open NumberField Finset Real
open scoped Classical
noncomputable section

variable {X : ℕ} {u : ℝ}

def inside (s : Cell X) (u : ℝ) := 1/u ∈ cellRegion s.1.val s.2

theorem inside_iff (s : Cell X) (hu : 1 ≤ u) :
    inside s u ↔ ⌊u⌋₊ = s.1.val ∧ (s.2 = true ↔ cellCut s.1.val < 1/u) := by
  obtain ⟨⟨j,hj⟩,b⟩ := s
  have hj' := (mem_Ico.mp hj).1
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast hj'
  have hu0 : 0 < u := by linarith
  have hlo := cell_width_nonneg hj' false
  have hhi := cell_width_nonneg hj' true
  simp only [cellWidth,Bool.false_eq_true,ite_false,ite_true,sub_nonneg] at hlo hhi
  simp only [inside,cellRegion,Nat.floor_eq_iff hu0.le]
  have e1 : (j:ℝ) ≤ u ↔ 1/u ≤ 1/(j:ℝ) := (one_div_le_one_div hu0 hj0).symm
  have e2 : u < (j:ℝ)+1 ↔ 1/((j:ℝ)+1) < 1/u :=
    (one_div_lt_one_div (by positivity) hu0).symm
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Set.mem_Ioc,
    e1,e2,true_iff,false_iff,not_lt] <;> grind

def currentCell {X : ℕ} (hu : 1 ≤ u) (hx : u < X) : Cell X :=
  (⟨⌊u⌋₊,mem_Ico.mpr ⟨Nat.le_floor (by simpa using hu),
    (Nat.floor_lt (by linarith : 0 ≤ u)).mpr hx⟩⟩,decide (cellCut ⌊u⌋₊ < 1/u))

theorem inside_current (hu : 1 ≤ u) (hx : u < X) : inside (currentCell hu hx) u := by
  rw [inside_iff _ hu]
  simp [currentCell]

theorem inside_unique (hu : 1 ≤ u) (hx : u < X) (s : Cell X) (h : inside s u) :
    s = currentCell hu hx := by
  obtain ⟨h₁,h₂⟩ := (inside_iff s hu).mp h
  apply Prod.ext
  · exact Subtype.ext h₁.symm
  · apply Bool.eq_iff_iff.mpr
    simpa [currentCell,h₁] using h₂

theorem cell_carry (hu : 1 ≤ u) (s : Cell X) (h : inside s u) :
    cellT s = (Trace.carry u:ℝ) := by
  rw [Trace.carry,(inside_iff s hu |>.mp h).1]
  rfl

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois ℚ E] [IsGalois F E]

def bandLabel (hF : Module.finrank ℚ F = 2) (s : BandSlot Gal(E/F) X) : Gal(E/ℚ) :=
  baseEquiv hF (s.1,s.2.1)

theorem band_partition (hF : Module.finrank ℚ F = 2)
    (g : Gal(E/ℚ)) (hu : 1 ≤ u) (hx : u < X) :
    ∃! s : BandSlot Gal(E/F) X, bandLabel hF s = g ∧ inside s.2.2 u := by
  let z := (baseEquiv hF).symm g
  refine ⟨(z.1,z.2,currentCell hu hx),⟨(baseEquiv hF).apply_symm_apply g,inside_current hu hx⟩,?_⟩
  rintro ⟨τ,b,s⟩ ⟨he,hs⟩
  have h : (τ,b) = z := (baseEquiv hF).injective (he.trans
    ((baseEquiv hF).apply_symm_apply g).symm)
  have h1 : τ = z.1 := congrArg Prod.fst h
  have h2 : b = z.2 := congrArg Prod.snd h
  rw [inside_unique hu hx s hs,h1,h2]

theorem band_value (hF : Module.finrank ℚ F = 2) (s : BandSlot Gal(E/F) X)
    (hu : 1 ≤ u) (hs : inside s.2.2 u) :
    bandTrace s = (Trace.carry u:ℝ) ∧
    bandOrder s = if selected F (bandLabel hF s) then Mixed.profile (1/u) else 0 := by
  refine ⟨cell_carry hu s.2.2 hs,?_⟩
  rw [bandLabel,baseEquiv_selected,cell_value (mem_Ico.mp s.2.2.1.property).1 s.2.2.2 hs]
  simp [bandOrder,cellA]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.band_partition
#print axioms Erdos137.Relative.band_value

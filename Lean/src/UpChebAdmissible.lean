import UpChebLaw
import UpChebBalance
namespace Erdos137.PrimeSplit
open NumberField Finset Real Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Erdos364.Relative Erdos137.Up
open NeutralSubstitution (Row Box logBand logBand_lo logBand_hi)
open scoped Classical Topology
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E] (φ : Gal(E/ℚ)) {t : ℝ} (m : Mesh t)
  (A : ↥m.s → ℕ) (y : Gal(E/F) → E)
  (S : Finset (FinPlace E)) (fl : FinPlace E → Erdos364.Relative.Flag F)
  {ρ s : ℝ}

local notation "τ" => target (F:=F) φ
local notation "T" => chosen m τ ρ s
local notation "n" => poleOrder m τ (fun _ => A) ρ s
local notation "b" => indexOf m τ ρ s

theorem integral_away (hρ : 0 < ρ) :
    ∀ᶠ s : ℝ in atTop, Disjoint S (chosen m τ ρ s) ∧
      ∀ v ∈ chosen m τ ρ s, v.abv (y (indexOf m τ ρ s v)) ≤ 1 := by
  have hi (g : Gal(E/F)) : ∀ᶠ v : FinPlace E in cofinite, v.abv (y g) ≤ 1 := by
    by_cases he : y g = 0
    · simp [he]
    have hh : ∀ᶠ v : FinPlace E in cofinite, v.abv (y g) = 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_one he)
    exact hh.mono fun _ hv => hv.le
  have h := all_large m τ hρ ((S.finite_toSet.eventually_cofinite_notMem).and
    (eventually_all.mpr hi))
  filter_upwards [h] with s hs
  exact ⟨disjoint_left.mpr fun v hv ht => (hs v ht).1 hv,fun v hv => (hs v hv).2 _⟩

theorem use_box {D : Band} (hlo : D.lo = s) (hhi : D.hi = s*ρ)
    (hρ : 1 ≤ ρ) (hy : ∀ v ∈ T, v.abv (y (b v)) ≤ 1)
    {Δ η ε : ℝ} (he : ε ≤ η) (hh : (Δ-η)*(ρ-1) ≤ η-ε)
    (x : Row E)
    (hx : ∀ v, (localBoxes φ D S T fl (y ∘ b) n v).Contains v x)
    (ha : ∀ v : InfinitePlace E, ∀ j, v (x j) ≤ exp (-((Δ-ε)*D.lo))) :
    allowed φ m A y S fl (Δ-η) D x := by
  have hs : 0 < s := hlo ▸ D.pos
  refine ⟨fun v hv => by simpa only [localBoxes,ite_eq_left hv] using hx v,?_,?_⟩
  · intro v hv
    have hc := hx v
    rw [localBoxes,ite_eq_right hv] at hc
    split at hc
    · rename_i ht
      right
      obtain ⟨⟨g,i⟩,_,hi⟩ := mem_biUnion.mp ht
      obtain ⟨hp,hf⟩ := (selected_iff ..).mp hi
      have heq := assigns m τ ρ s (target_inj φ) hρ hs hi
      refine ⟨g,i,hf,?_,?_,?_⟩
      · rw [inRange,hlo,hhi]
        exact (cut_iff _ (zero_lt_one.trans_le hρ) hs _).mp hp
      · simpa only [indexOf,heq] using hy v ht
      · simpa only [Function.comp_apply,poleOrder,indexOf,heq] using hc
    · exact Or.inl hc
  · intro v k u hu hu'
    rw [hhi,← hlo] at hu'
    exact (ha v k).trans (arch_allowed D.pos hu hu' he hh)

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.integral_away
#print axioms Erdos137.PrimeSplit.use_box

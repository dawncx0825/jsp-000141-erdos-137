import PriceDiagonal
import PriceLevels

namespace Erdos137.Relative
open Real Finset NumberField Erdos364.Relative Scalar
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section

theorem mix_change (t a b a' b' d c q r : ℝ)
    (h₁ : (a'-a)/d = c*((0+1/2)*q + r))
    (h₂ : (b'-b)/d = c*((1+1/2)*q + r)) :
    mixedRate (fun _ => a') (fun _ => a'+b') t/d =
      mixedRate (fun _ => a) (fun _ => a+b) t/d +
        c*((bandLevel t:ℝ)^2/2*q + bandLevel t*r) := by
  unfold mixedRate bandLevel
  by_cases h : t ∈ Set.Ioc (3/10:ℝ) 1
  · have hl : t ∈ Set.Ioc (3/25:ℝ) 1 := ⟨lt_trans (by norm_num) h.1,h.2⟩
    have hn : t ∉ Set.Ioc (3/25:ℝ) (3/10) := fun hn => h.1.not_ge hn.2
    simp only [Set.indicator,ite_eq_left h,ite_eq_left hl,ite_eq_right hn,zero_add,
      Nat.cast_add,Nat.cast_one,add_div]
    rw [sub_div] at h₁ h₂
    linear_combination h₁ + h₂
  by_cases hl : t ∈ Set.Ioc (3/25:ℝ) 1
  · have he : t ∈ Set.Ioc (3/25:ℝ) (3/10) := ⟨hl.1, le_of_not_gt fun he => h ⟨he,hl.2⟩⟩
    simp only [Set.indicator,ite_eq_right h,ite_eq_left hl,ite_eq_left he,add_zero,
      Nat.cast_one]
    rw [sub_div] at h₁
    linear_combination h₁
  · have hn : t ∉ Set.Ioc (3/25:ℝ) (3/10) := fun hn => hl ⟨hn.1,hn.2.trans (by norm_num)⟩
    simp [Set.indicator,h,hl,hn]

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : FinPlace E} {D : LocalPair F E v.resPrime}
  {z : Fin 2 → 𝓞 E} {f : Flag F} {S : Selected v D z f}
  {χ : ℂ_[v.resPrime]} {w : ℝ} (B : ∀ i, Wave S χ w i) (t : ℝ) (m : ℕ)
  [LinearOrder (Branch E ((emb v 1).comp (algebraMap F E)))]
  (X : ∀ σ, FullTurn (B m).B D.A (activePast B t m) σ 0)
  (Y : ∀ σ, FullTurn (B m).B D.A (activePast B t m) σ 1)

/-- Sum of the logarithmic prices of the actual graded determinants,
with the per-turn Teichmüller row normalization. -/
def bandRaw (n : ℕ) :=
  let p := (v.resPrime.val:ℝ)
  let a := ∑ σ, (X σ).raw n
  let b := ∑ σ, (Y σ).raw n
  mixedRate (fun _ => a) (fun _ => a+b) (t/p^m) / p^m

def pulseLevel (p : Nat.Primes) (t : ℝ) (m : ℕ) := bandLevel (t/(p.val:ℝ)^m)

abbrev CoreSlots (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (v : FinPlace E) :=
  Fin 4 × Branch E ((emb v 1).comp (algebraMap F E))

def coreContact (D : LocalPair F E v.resPrime) (t : ℝ) :=
  contact (fun x y : CoreSlots F E v => connection D.Q x.1.val x.2 y.1.val y.2)
    (fun x => (pulseLevel v.resPrime t x.1.val:ℝ))

theorem raw_level (n : ℕ) :
    bandRaw B t m X Y n = bandMinors B t m X Y n +
      ((n:ℝ)+1)*(n/2:ℝ)^2 *
        Price.levelCost (connection D.Q (φ:=(emb v 1).comp (algebraMap F E)))
          (pulseLevel v.resPrime t) m := by
  unfold bandRaw bandMinors Price.levelCost
  dsimp only
  refine mix_change _ _ _ _ _ _ _ _ _ ?_ ?_
  · simpa only [Nat.cast_zero] using! turn_cost_sum X n
  · simpa only [Nat.cast_one] using! turn_cost_sum Y n

theorem raw_all (X₀ : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 0)
    (Y₀ : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 1) (n : ℕ) :
    (∑ m ∈ range 4, bandRaw B t m (X₀ m) (Y₀ m) n) =
      (∑ m ∈ range 4, bandMinors B t m (X₀ m) (Y₀ m) n) +
        ((n:ℝ)+1)*(n/2:ℝ)^2 * coreContact (v:=v) D t := by
  simp only [raw_level,sum_add_distrib,← mul_sum]
  rw [coreContact,Price.all_levels _ _ 4 (fun m σ i τ => connect_symm D.Q m i σ τ)]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.raw_all

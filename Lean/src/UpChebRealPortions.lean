import UpChebRealCalendar

namespace Erdos137.PrimeSplit
open NumberField Filter Finset Real Erdos137.Up.Calendar
open scoped Classical Topology
noncomputable section

theorem charge_fin (l : List Nat.Primes) :
    (∑ j : Fin l.length, log (l.get j).val) = charge l := by
  have he := List.ofFn_get l
  unfold charge
  conv_rhs => rw [← he,List.map_ofFn,List.sum_ofFn]
  rfl

theorem portions (K : Type) [Field K] [NumberField K] :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ 0 < D ∧
      ∀ᶠ G : ℕ in atTop, ∀ (p₀ : Nat.Primes) (U : ℝ),
      (150 * (D:ℝ) + 6) * (log G)^6 ≤ U →
      ∃ (n : ℕ) (p : Fin n → Nat.Primes) (w : Fin n → ℝ), 0 < n ∧
        (n:ℝ) ≤ (25*(D:ℝ)+1)*(log G)^4 ∧
        (∑ j, w j) = U ∧ 0 ≤ U-∑ j, log (p j).val ∧ U-∑ j, log (p j).val < (eps G)^2 ∧
        ∀ j, p j ≠ p₀ ∧ Eligible K C (p j) ∧ 4*(log G)^2 < log (p j).val ∧
          log (p j).val ≤ w j ∧ w j ≤ log (p j).val + (eps G)^2 := by
  obtain ⟨C,D,hC,hD,hs⟩ := calendar_presets K
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hs,go.eventually (eventually_ge_atTop 1)] with G hG hg p₀ U hU
  obtain ⟨l,hl,hp,hlo,hhi⟩ := hG p₀ U hU
  have hlen : 0 < l.length := by
    apply List.length_pos_iff.mpr
    rintro rfl
    have he : eps G ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg (log G)])
    have hu : (1:ℝ) ≤ U := le_trans ((one_le_mul_of_one_le_of_one_le
      (by linarith [Nat.cast_nonneg (α:=ℝ) D] : (1:ℝ) ≤ 150*D+6) (one_le_pow₀ hg))) hU
    have hh : (eps G)^2 ≤ 1 := pow_le_one₀ (eps_pos G).le he
    simp [charge] at hhi
    linarith
  let i : Fin l.length := ⟨0,hlen⟩
  let w := fun j => log (l.get j).val + (if j = i then U-charge l else 0)
  refine ⟨l.length,l.get,w,hlen,hl,?_,by rwa [charge_fin],by rwa [charge_fin],?_⟩
  · unfold w
    rw [sum_add_distrib,charge_fin]
    simp
  · intro j
    obtain ⟨hne,he,hp',_⟩ := hp _ (List.get_mem l j)
    refine ⟨hne,he,hp',?_⟩
    unfold w
    split <;> constructor <;> linarith [sq_nonneg (eps G)]

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.portions

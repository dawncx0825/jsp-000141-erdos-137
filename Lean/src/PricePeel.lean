import PriceAdic
import Mathlib.RingTheory.Filtration

namespace Erdos137.Price
open NumberField Finset Polynomial
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E]
  (P : Ideal (𝓞 E)) [hP : P.IsMaximal]

def depth (x : 𝓞 E) := multiplicity P (Ideal.span {x})

theorem finite_m {J : Ideal (𝓞 E)} (h : J ≠ ⊥) : FiniteMultiplicity P J := by
  by_contra hn
  apply h
  apply le_bot_iff.mp
  rw [← P.iInf_pow_eq_bot_of_isDomain hP.ne_top]
  exact le_iInf fun n => Ideal.dvd_iff_le.mp (by by_contra h; exact hn ⟨n,fun hd => h ((pow_dvd_pow P (Nat.le_succ n)).trans hd)⟩)

theorem depth_mem {x : 𝓞 E} (hx : x ≠ 0) {n : ℕ} :
    x ∈ P^n ↔ n ≤ depth P x := by
  have hf := finite_m P (J:=Ideal.span {x}) (by simpa using hx)
  rw [depth,← hf.pow_dvd_iff_le_multiplicity,Ideal.dvd_span_singleton]

theorem depth_mul (hp : P ≠ ⊥) {x y : 𝓞 E} (hx : x ≠ 0) (hy : y ≠ 0) :
    depth P (x*y) = depth P x + depth P y := by
  unfold depth
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact multiplicity_mul ((Ideal.prime_iff_isPrime hp).mpr inferInstance)
    (finite_m P (by rw [Ideal.span_singleton_mul_span_singleton]; simpa using mul_ne_zero hx hy))

/-- Successive division by a linear factor loses only a bounded amount of precision at
the remaining roots. The prefactor c keeps the value at t fixed during induction. -/
theorem peel {ι : Type} (hp : P ≠ ⊥) (s : Finset ι) (z : ι → 𝓞 E) (hz : Function.Injective z)
    (t x c : 𝓞 E) (m : ℕ) (hc : c ∈ P^m)
    (ha : ∀ n : ℕ, ∃ F : (𝓞 E)[X],
      x - c * F.eval t ∈ P^n ∧ ∀ i ∈ s, F.eval (z i) ∈ P^n) :
    x ∈ P^(m + ∑ i ∈ s, depth P (t - z i)) := by
  induction s using Finset.induction_on generalizing c m with
  | empty =>
    obtain ⟨F,hF,_⟩ := ha m
    simpa using (P^m).add_mem hF ((P^m).mul_mem_right (F.eval t) hc)
  | @insert j s hj ih =>
    rw [sum_insert hj,← add_assoc]
    have hmem : t-z j ∈ P^(depth P (t-z j)) :=
      Ideal.dvd_span_singleton.mp (pow_multiplicity_dvd ..)
    apply ih (c*(t-z j)) _ (by rw [pow_add]; exact Ideal.mul_mem_mul hc hmem)
    intro n
    let d := ∑ i ∈ s, depth P (z i - z j)
    obtain ⟨F,hF,hr⟩ := ha (n+d)
    obtain ⟨G,hG⟩ := X_sub_C_dvd_sub_C_eval (p:=F) (a:=z j)
    have h (u : 𝓞 E) : F.eval u - F.eval (z j) = (u-z j)*G.eval u := by
      simpa using congrArg (Polynomial.eval u) hG
    have hb := hr j (mem_insert_self ..)
    refine ⟨G,?_,fun i hi => ?_⟩
    · rw [mul_assoc,← h,mul_sub]
      apply Ideal.pow_le_pow_right (by omega : n ≤ n+d)
      convert (P^(n+d)).add_mem hF ((P^(n+d)).mul_mem_left c hb) using 1
      ring
    · by_cases h0 : G.eval (z i) = 0
      · simp [h0]
      have hne : z i - z j ≠ 0 := sub_ne_zero.mpr (hz.ne fun h => hj (h ▸ hi))
      have h1 := (P^(n+d)).sub_mem (hr i (mem_insert_of_mem hi)) hb
      rw [h,depth_mem P (mul_ne_zero hne h0),depth_mul P hp hne h0] at h1
      rw [depth_mem P h0]
      have h2 : depth P (z i - z j) ≤ d := single_le_sum (f:=fun i => depth P (z i - z j))
        (fun _ _ => Nat.zero_le _) hi
      omega

variable [Finite (𝓞 E ⧸ P)]

theorem uniform_injective {w : 𝓞 E} (hw : depth P w = 1) :
    Function.Injective (fun σ : inertia P => σ.val • w) := by
  intro σ τ h
  dsimp only at h
  have hh (x : 𝓞 E) : σ.val • x = τ.val • x := by
    apply sub_eq_zero.mp
    rw [← Ideal.mem_bot,← P.iInf_pow_eq_bot_of_isDomain hP.ne_top,Ideal.mem_iInf]
    intro n
    obtain ⟨F,hF⟩ := approx_param P hw x n
    have he := (P^n).sub_mem (hF σ) (hF τ)
    rwa [h,sub_sub_sub_cancel_right] at he
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  obtain ⟨a,b,hb,ha⟩ := IsFractionRing.div_surjective (𝓞 E) x
  rw [← ha,map_div₀,map_div₀]
  exact congrArg₂ (· / ·) (congrArg (fun r : 𝓞 E => (r:E)) (hh a))
    (congrArg (fun r : 𝓞 E => (r:E)) (hh b))

end
end Erdos137.Price
#print axioms Erdos137.Price.peel
#print axioms Erdos137.Price.uniform_injective

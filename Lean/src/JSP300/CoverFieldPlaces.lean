import JSP300.StabilityMass
import Mathlib.RingTheory.RamificationInertia.Basic

namespace Erdos364.CoverField
open NumberField IsDedekindDomain Finset Stability Real
noncomputable section
open scoped Classical

variable {E K : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]

def below (E : Type*) [Field E] [NumberField E] [Algebra E K] (w : FinitePlace K) :
    FinitePlace E := FinitePlace.mk (w.maximalIdeal.under (𝓞 E))

def localDegree (E : Type*) [Field E] [NumberField E] [Algebra E K] (w : FinitePlace K) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 E) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 E)

lemma localDegree_pos (w : FinitePlace K) : 0 < localDegree E w :=
  mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 E))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 E))

theorem place_map (w : FinitePlace K) (x : E) :
    w (algebraMap E K x) = below E w x ^ localDegree E w := by
  let p := w.maximalIdeal.under (𝓞 E)
  have : w.maximalIdeal.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap p w.maximalIdeal x
  change FinitePlace.mk w.maximalIdeal _ = FinitePlace.mk p x ^ localDegree E w at h
  rwa [FinitePlace.mk_maximalIdeal] at h

theorem place_order (w : FinitePlace K) (x y : E) :
    w (algebraMap E K x) ≤ w (algebraMap E K y) ↔ below E w x ≤ below E w y := by
  rw [place_map,place_map]
  exact pow_le_pow_iff_left₀ ((below E w).val.nonneg x) ((below E w).val.nonneg y)
    (localDegree_pos (E:=E) w).ne'

theorem place_nat (w : FinitePlace K) (m : ℕ) :
    w m = below E w m ^ localDegree E w := by
  simpa only [map_natCast] using place_map w (m:E)

theorem active_below {w : FinitePlace K} {n : ℕ} (hn : 1 < n) :
    w ∈ active K n hn ↔ below E w ∈ active E n hn := by
  rw [active,active,mem_places,mem_places]
  have h : w n = 1 ↔ below E w n = 1 := by
    rw [place_nat (E:=E)]
    exact pow_eq_one_iff_of_nonneg ((below E w).val.nonneg (n:E)) (localDegree_pos w).ne'
  exact not_congr h

theorem mass_below (w : FinitePlace K) (n : ℕ) :
    mass n w = (localDegree E w : ℝ) / (Module.finrank E K : ℝ) * mass n (below E w) := by
  have hdeg : degree K = degree E * (Module.finrank E K : ℝ) := by
    unfold degree
    exact_mod_cast (Module.finrank_mul_finrank ℚ E K).symm
  have h6 : w 6 = below E w 6 ^ localDegree E w := by simpa only [map_ofNat] using place_map w (6:E)
  unfold mass
  rw [h6,place_nat (E:=E),log_pow,log_pow,hdeg]
  ring

def liftPrime (v : FinitePlace E) (P : v.maximalIdeal.asIdeal.primesOver (𝓞 K)) :
    FinitePlace K :=
  FinitePlace.mk ⟨P.val,P.property.1,
    Ideal.ne_bot_of_mem_primesOver v.maximalIdeal.ne_bot P.property⟩

lemma below_liftPrime (v : FinitePlace E) (P : v.maximalIdeal.asIdeal.primesOver (𝓞 K)) :
    below E (liftPrime v P) = v := by
  have h : P.val.LiesOver v.maximalIdeal.asIdeal := P.property.2
  apply (FinitePlace.maximalIdeal_inj _ _).mp
  unfold below liftPrime
  rw [FinitePlace.maximalIdeal_mk,FinitePlace.maximalIdeal_mk]
  exact HeightOneSpectrum.ext (Ideal.over_def P.val v.maximalIdeal.asIdeal).symm

lemma liftPrime_surjective {v : FinitePlace E} {w : FinitePlace K} (h : below E w = v) :
    ∃ P : v.maximalIdeal.asIdeal.primesOver (𝓞 K), liftPrime v P = w := by
  subst v
  have h : w.maximalIdeal.asIdeal.LiesOver (below E w).maximalIdeal.asIdeal := by
    unfold below
    rw [FinitePlace.maximalIdeal_mk]
    exact ⟨rfl⟩
  exact ⟨⟨w.maximalIdeal.asIdeal,w.maximalIdeal.isPrime,h⟩,FinitePlace.mk_maximalIdeal w⟩

lemma liftPrime_injective (v : FinitePlace E) :
    Function.Injective (liftPrime (K:=K) v) := by
  intro P Q h
  have hm := congrArg FinitePlace.maximalIdeal h
  unfold liftPrime at hm
  rw [FinitePlace.maximalIdeal_mk,FinitePlace.maximalIdeal_mk] at hm
  exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal hm)

theorem sum_localDegree (v : FinitePlace E) :
    ∑ P : v.maximalIdeal.asIdeal.primesOver (𝓞 K), localDegree E (liftPrime v P)
      = Module.finrank E K := by
  rw [IsFractionRing.finrank_eq (𝓞 E) E (𝓞 K) K,
    ← Ideal.sum_ramification_inertia_eq_finrank v.maximalIdeal.asIdeal (𝓞 K)]
  apply sum_congr rfl
  intro P _
  unfold localDegree liftPrime
  rw [FinitePlace.maximalIdeal_mk]

theorem below_surjective : Function.Surjective (below (K:=K) E) := by
  intro v
  have h : Nonempty (v.maximalIdeal.asIdeal.primesOver (𝓞 K)) := by
    by_contra! hn
    have ht := sum_localDegree (K:=K) v
    rw [sum_of_isEmpty] at ht
    exact Module.finrank_pos.ne ht
  obtain ⟨P⟩ := h
  exact ⟨liftPrime v P,below_liftPrime v P⟩

theorem sum_localDegree_filter (v : FinitePlace E) (s : Finset (FinitePlace K))
    (h : ∀ w, below E w = v → w ∈ s) :
    ∑ w ∈ s with below E w = v, localDegree E w = Module.finrank E K := by
  rw [← sum_localDegree v]
  symm
  refine sum_bij (fun P _ => liftPrime v P) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro P _
    exact mem_filter.mpr ⟨h _ (below_liftPrime v P),below_liftPrime v P⟩
  · exact fun _ _ _ _ h => liftPrime_injective v h
  · intro w hw
    have hh : below E w = v := (mem_filter.mp hw).2
    obtain ⟨P,hP⟩ := liftPrime_surjective hh
    exact ⟨P,mem_univ _,hP⟩

end
end Erdos364.CoverField

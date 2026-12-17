import ScalarFrameCarrySupport
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

namespace Pool
variable {T : Finset (FinPlace K)} (v : FinPlace K)

abbrev Places (T : Finset (FinPlace K)) := Gal(K/ℚ) ⊕ ↥T

def label (T : Finset (FinPlace K)) : Places T → FinPlace K :=
  Sum.elim (fun g => g⁻¹ • v) Subtype.val

def orders (T : Finset (FinPlace K)) (a b : ℕ) : Places T → ℕ :=
  Sum.elim (fun _ => a) (fun i => multiplicity T i.val * b)

def marked (T : Finset (FinPlace K)) : Finset (Places T) :=
  univ.map (Function.Embedding.inl)

def modulus (T : Finset (FinPlace K)) (a b : ℕ) : ℕ :=
  v.resPrime.val ^ a * support T ^ b

variable {v}

theorem separated (h : ¬ v.resPrime.val ∣ support T) (g : Gal(K/ℚ)) (i : ↥T) :
    g⁻¹ • v ≠ i.val := by
  intro he
  apply h
  have hu := support_dvd i.val i.property
  rw [← he] at hu
  simpa using hu

theorem injective (h : ¬ v.resPrime.val ∣ support T) (he : v.e = 1) (hf : v.f = 1) :
    Function.Injective (label v T) := by
  rintro (g | i) (g' | j) h'
  · exact congrArg Sum.inl (inv_injective (split_orbit he hf (congrArg
      (fun w : FinPlace K => w.asIdeal) h')))
  · exact False.elim (separated h g j h')
  · exact False.elim (separated h g' i h'.symm)
  · exact congrArg Sum.inr (Subtype.ext h')

theorem build (h : ¬ v.resPrime.val ∣ support T) (he : v.e = 1) (hf : v.f = 1) :
    ∃ c : Context K (Places T), c.v = label v T ∧
      Within (RingOfIntegers.basis K) (log ((v.resPrime.val * support T)^2 : ℕ)) c.δ := by
  let m := (v.resPrime.val*support T)^2
  have hp := v.resPrime.property.pos
  have ht := support_pos T
  let _ : NeZero m := ⟨by unfold m; positivity⟩
  have hm : ∀ i, (label v T i).resPrime.val^2 ∣ m := by
    rintro (g | i)
    · simp only [label,Sum.elim_inl,FinPlace.resPrime_smul]
      exact pow_dvd_pow_of_dvd (dvd_mul_right ..) _
    · exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right (support_dvd i.val i.property) _) _
  obtain ⟨δ,hδ,hs⟩ := Local.shared_small (label v T) (injective h he hf) m hm
  exact ⟨⟨_,injective h he hf,δ,fun i => (hs i).1,fun i => (hs i).2⟩,rfl,hδ⟩

variable [IsGalois ℚ K]
theorem upper (T : Finset (FinPlace K)) (he : v.e = 1) (hf : v.f = 1) :
    ∏ i ∈ marked T, (label v T i).asIdeal = Ideal.span {(v.resPrime.val:𝓞 K)} := by
  rw [marked,Finset.prod_map]
  exact (full_span he hf (Equiv.refl _)).symm

theorem lower (hT : Closed T) (he : v.e = 1) (hf : v.f = 1) (a b : ℕ) :
    ∏ i, (label v T i).asIdeal ^ orders T a b i = Ideal.span {(modulus v T a b:𝓞 K)} := by
  rw [Fintype.prod_sum_type,modulus,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    ← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_pow,
    ← Ideal.span_singleton_pow,full_span he hf (Equiv.refl _),← hT.product]
  simp only [orders,label,Sum.elim_inl,Sum.elim_inr,pow_mul,Finset.prod_pow,Equiv.refl_apply]

theorem valid (hT : Closed T) (he : v.e = 1) (hf : v.f = 1)
    {c : Context K (Places T)} (hc : c.v = label v T) (a b : ℕ) {d : ℕ} (hd : d ≤ n) :
    c.Moduli (Context.layers n (orders T a b) (marked T) d)
      (Context.width n (modulus v T a b) v.resPrime.val d) :=
  c.widths hd (by rw [hc];exact lower hT he hf a b) (by rw [hc];exact upper T he hf)

end Pool

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry

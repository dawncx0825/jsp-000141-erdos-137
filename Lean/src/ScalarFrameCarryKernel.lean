import ScalarFrameCarryExtract
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

namespace Local
open IsLocalRing
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
  {δ : 𝓞 K} (hd : δ ∈ v.asIdeal) (hn : δ ∉ v.asIdeal^2)
  {n : ℕ} (hp : 0 < n)


theorem lower {b k : ℕ} (hb : b ≤ k) (x y : Vec K n)
    (h : key hd hn hp k x = key hd hn hp k y) :
    key hd hn hp b x = key hd hn hp b y := by
  let M := model hd hn hp
  let f := Polynomial.evaluate M.r M.s.T n
  exact (M.s.eq b (f x) (f y)).mpr
    (dvd_trans (pow_dvd_pow _ hb) ((M.s.eq k (f x) (f y)).mp h))

theorem flip {X Y Z : Type} [Finite Y] (f : X → Y) (g : X → Z)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hc : Nat.card Y = Nat.card Z) (h : ∀ x y, f x = f y → g x = g y)
    (x y : X) (he : g x = g y) : f x = f y := by
  let u := g ∘ Function.surjInv hf
  have hu (z : X) : u (f z) = g z := h _ _ (Function.surjInv_eq hf _)
  have hs : Function.Surjective u := by
    intro z
    obtain ⟨x,rfl⟩ := hg z
    exact ⟨f x,hu x⟩
  exact ((Nat.bijective_iff_surjective_and_card u).mpr ⟨hs,hc⟩).1 (by rw [hu,hu,he])

theorem prefix_mem {k a : ℕ} (hk : n*a ≤ k) (x y : Vec K n)
    (h : key hd hn hp k x = key hd hn hp k y) : ∀ i, x i - y i ∈ v.asIdeal^a := by
  let D := 𝓞 K ⧸ v.asIdeal^a
  let f : Vec K n → Fin n → D := fun z i => Ideal.Quotient.mk (v.asIdeal^a) (z i)
  have hf : Function.Surjective f := fun z =>
    ⟨fun i => (Ideal.Quotient.mk_surjective (z i)).choose,
      funext fun i => (Ideal.Quotient.mk_surjective (z i)).choose_spec⟩
  have hc : Nat.card (Fin n → D) = Nat.card (Layers hd hn hp (n*a)) := by
    rw [Nat.card_fun,Nat.card_fin,size]
    have h₀ : Nat.card D = Ideal.absNorm (v.asIdeal^a) := (Ideal.absNorm_apply _).symm
    rw [h₀,map_pow,← pow_mul,mul_comm a]
  have hpos : 0 < Nat.card (Fin n → D) := by
    rw [hc,size,v.absNorm_eq]
    exact pow_pos (pow_pos v.resPrime.property.pos _) _
  let _ := (Nat.card_pos_iff.mp hpos).2
  have he := flip f _ hf (key_surj hd hn hp (n*a)) hc (fun z w ez =>
    equal hd hn hp (le_refl (n*a)) z w (fun i => Ideal.Quotient.eq.mp (congrFun ez i)))
    x y (lower hd hn hp hk x y h)
  exact fun i => Ideal.Quotient.eq.mp (congrFun he i)
end Local

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry

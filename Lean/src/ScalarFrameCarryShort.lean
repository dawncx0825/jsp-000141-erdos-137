import OAI.NumberTheory.Beal.Width.Shape
import ScalarFrameCarryNorm
import ScalarFrameCarryCollision
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

namespace Shear
variable {p d : ℕ}


theorem norm_small {x : 𝓞 K} {r : ℝ}
    (h : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ r) (hr : r ^ Module.finrank ℚ K < (p:ℝ)) :
    (Algebra.norm ℤ x).natAbs < p := by
  suffices |(Algebra.norm ℤ x : ℝ)| < (p:ℝ) by
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs]
    exact_mod_cast this
  refine lt_of_le_of_lt ?_ hr
  rw [show |(Algebra.norm ℤ x : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x:K))‖ by
      rw [← Algebra.coe_norm_int,map_intCast,Complex.norm_intCast],Algebra.norm_eq_prod_embeddings,norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => h σ.toRingHom)).trans_eq
    (by rw [Finset.prod_const,Finset.card_univ,AlgHom.card])

theorem survives {x y : 𝓞 K} {r : ℝ} (hp : p.Prime)
    (hx : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ r) (hy : ∀ σ : K →+* ℂ, ‖σ y‖ ≤ r)
    (hr : (2*r) ^ Module.finrank ℚ K < (p:ℝ)) (hne : x ≠ y) :
    IsUnit (modO p x - modO p y) := by
  rw [← map_sub]
  refine unit hp (sub_ne_zero.mpr hne) (norm_small ?_ hr)
  intro σ
  change ‖σ ((x:K) - (y:K))‖ ≤ _
  rw [map_sub,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hx σ) (hy σ))

theorem nontrivial (K : Type) [Field K] [NumberField K] (hp : p.Prime) :
    Nontrivial (ModO K p) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let := Fintype.ofFinite (ModO K p)
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [← Nat.card_eq_fintype_card,ModO.card]
  exact one_lt_pow₀ hp.one_lt (Module.finrank_pos (R:=ℚ) (M:=K)).ne'


theorem attain (hd : d ≤ n) [Fintype (ModO K p)] (hp : p.Prime) {X : Type} [Fintype X] [Nonempty X]
    (f : X → Vec K n) (hf : Function.Injective f)
    {r : ℝ} (hs : ∀ x j (σ : K →+* ℂ), ‖σ (f x j)‖ ≤ r)
    (hr : (2*r) ^ Module.finrank ℚ K < (p:ℝ)) :
    ∃ U : Fin d → Fin n → ModO K p, 𝔼 z, Hashing.skip
      (fun x => project hd U (fun i => modO p (f x i))) z ≤
      ((p:ℝ)^Module.finrank ℚ K)^d/Fintype.card X := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let := nontrivial K hp
  let g := fun x i => modO p (f x i)
  have hj : Function.Injective g := by
    intro x y h
    apply hf
    apply funext; intro i
    by_contra hne
    exact (survives hp (hs x i) (hs y i) hr hne).ne_zero (sub_eq_zero.mpr (congrFun h i))
  have hu (x y : X) (j : Fin n) (h : g x j ≠ g y j) : IsUnit (g y j - g x j) :=
    survives hp (hs y j) (hs x j) hr (fun he => h (congrArg (modO p) he.symm))
  obtain ⟨U,hU⟩ := choose hd g hj hu
  refine ⟨U,?_⟩
  rw [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card (α := ModO K p),
    ModO.card,Nat.cast_pow,Nat.cast_pow] at hU
  exact hU

end Shear

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry

namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


namespace Shear
variable {A : Type} [CommRing A] {n d : ℕ} (hd : d ≤ n)


variable (U : Fin d → Fin n → A)
def lin : (Fin n → A) →ₗ[A] (Fin n → A) where
  toFun := apply hd U
  map_add' x y := by
    apply funext; intro i
    by_cases h : i.val < d
    · simp only [Pi.add_apply,apply,project,h,dite_eq_left,mul_add]
      rw [add_add_add_comm,← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split <;> simp
    · simp [apply,h]
  map_smul' a x := by
    apply funext; intro i
    by_cases h : i.val < d
    · simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,apply,project,h,dite_eq_left,
        mul_add,Finset.mul_sum,mul_ite,mul_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split <;> first | rfl | ring
    · simp [apply,h]

theorem map_apply {B : Type} [CommRing B] (f : A →+* B) (x : Fin n → A) (i : Fin n) :
    f (lin hd U x i) = apply hd (fun j k => f (U j k)) (f ∘ x) i := by
  change f (apply hd U x i) = _
  by_cases h : i.val < d
  · simp [apply,h,project,map_sum,apply_ite]
  · simp [apply,h]

theorem project_map {B : Type} [CommRing B] (f : A →+* B) (x : Fin n → A) (i : Fin d) :
    f (lin hd U x (i.castLE hd)) = project hd (fun j k => f (U j k)) (f ∘ x) i := by
  rw [map_apply]
  simp only [apply,Fin.val_castLE,dite_eq_left i.isLt]

theorem project_sub (x y : Fin n → A) : project hd U (x-y) =
    project hd U x - project hd U y := by
  have he (z : Fin n → A) (i : Fin d) : project hd U z i = lin hd U z (i.castLE hd) := by
    change _ = apply _ _ _ _
    simp [apply,i.isLt]
  apply funext; intro i
  simp [Pi.sub_apply,he,map_sub]

end Shear
variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

namespace Shear
variable {p d : ℕ}


variable (hd : d ≤ n) (U : Fin d → Fin n → 𝓞 K)
  {H : ℕ}

def merge (s : (Fin d → ModO K p) → Vec K n)
    (x : (Fin n → ModO K H) × (Fin d → ModO K p)) : Vec K n :=
  (fun i => ModO.rep (RingOfIntegers.basis K) (x.1 i)) + (H : 𝓞 K) • s x.2

theorem low (s : (Fin d → ModO K p) → Vec K n)
    (x : (Fin n → ModO K H) × (Fin d → ModO K p)) :
    (modO H) ∘ lin hd U (merge s x) =
      apply hd (fun j k => modO H (U j k)) x.1 := by
  have h : modO H ∘ merge s x = x.1 := by
    apply funext; intro i
    simp [merge,Function.comp_apply]
  apply funext; intro i
  rw [Function.comp_apply,map_apply,h]

def Exposes (s : (Fin d → ModO K p) → Vec K n) : Prop :=
  ∀ x i, modO p (lin hd U (s x) (i.castLE hd)) = x i

theorem high [NeZero H] {s : (Fin d → ModO K p) → Vec K n} (hs : Exposes hd U s)
    (x y : (Fin n → ModO K H) × (Fin d → ModO K p)) (h₁ : x.1 = y.1)
    (he : ∀ i : Fin d, modO (H*p) (lin hd U (merge s x) (i.castLE hd)) =
       modO (H*p) (lin hd U (merge s y) (i.castLE hd))) : x.2 = y.2 := by
  apply funext; intro i
  rw [← hs x.2 i,← hs y.2 i,← sub_eq_zero,← map_sub,modO_eq_zero]
  have h := he i
  rw [← sub_eq_zero,← map_sub,modO_eq_zero,Nat.cast_mul] at h
  simp only [merge,h₁,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    add_sub_add_left_eq_sub,← mul_sub] at h
  exact (mul_dvd_mul_iff_left (by exact_mod_cast NeZero.ne H : (H:𝓞 K) ≠ 0)).mp h

theorem lift_full [NeZero H] {s : (Fin d → ModO K p) → Vec K n} (hs : Exposes hd U s)
    (x y : (Fin n → ModO K H) × (Fin d → ModO K p))
    (he : ∀ j, modO (Context.width n H p d j) (lin hd U (merge s x) j) =
       modO (Context.width n H p d j) (lin hd U (merge s y) j)) : x = y := by
  have h₁ : x.1 = y.1 := by
    apply inj hd (fun j k => modO H (U j k))
    rw [← low hd U s x,← low hd U s y]
    apply funext; intro i
    have hi := he i
    rw [← sub_eq_zero,← map_sub,modO_eq_zero,Context.width,Nat.cast_mul] at hi
    rw [Function.comp_apply,Function.comp_apply,← sub_eq_zero,← map_sub,modO_eq_zero]
    exact dvd_trans (dvd_mul_right _ _) hi
  refine Prod.ext h₁ (high hd U hs x y h₁ fun i => ?_)
  have hi := he (i.castLE hd)
  have hw : Context.width n H p d (i.castLE hd) = H*p := by
    unfold Context.width
    split
    · rfl
    · exact False.elim (by rename_i h; exact h i.isLt)
  rw [hw] at hi
  exact hi

end Shear

namespace Context
variable (c : Context K I) (hp : 0 < n) (D : I → ℕ)
  {p d H : ℕ} [NeZero H] [NeZero p]

omit [NeZero p] in
theorem alphabet (hd : d ≤ n) (hu : c.Moduli D (width n H p d))
    (U : Fin d → Fin n → 𝓞 K) {s : (Fin d → ModO K p) → Vec K n}
    (hs : Shear.Exposes hd U s) :
    Function.Bijective (fun x : (Fin n → ModO K H) × (Fin d → ModO K p) =>
      c.reduce hp D (Shear.lin hd U (Shear.merge s x))) := by
  let f := fun x : (Fin n → ModO K H) × (Fin d → ModO K p) =>
      c.reduce hp D (Shear.lin hd U (Shear.merge s x))
  have hi : Function.Injective f := fun x y he => Shear.lift_full hd U hs x y
    ((c.coordinates hp D hu _ _).mp he)
  have hc : Nat.card ((Fin n → ModO K H) × (Fin d → ModO K p)) =
      Nat.card (c.Global hp D) := by
    rw [c.size_of_moduli hp D hu,Finset.prod_pow,prod_width hd,mul_pow,
      Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,
      ModO.card,ModO.card,pow_right_comm H,pow_right_comm p]
  let := c.finite hp D
  exact (Nat.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩

end Context


end
end Erdos137.Scalar.Frame.Cold.Prior.Carry

namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

namespace Shear
variable {p d : ℕ}


variable {X : Type} [Fintype X] [Nonempty X] {r : ℝ}
def Probe (hd : d ≤ n) (U : Fin d → Fin n → ModO K p) (x : Vec K n) :=
  project hd U (modO p ∘ x)

def lift (U : Fin d → Fin n → ModO K p) (i : Fin d) (j : Fin n) : 𝓞 K :=
  ModO.rep (RingOfIntegers.basis K) (U i j)

omit [NumberField K] in
theorem probe_sub (hd : d ≤ n) (U : Fin d → Fin n → ModO K p) (x y : Vec K n) :
    Probe hd U (x-y) = Probe hd U x - Probe hd U y := by
  unfold Probe
  rw [← project_sub]
  exact congrArg _ (funext fun i => map_sub _ _ _)

theorem expose (hd : d ≤ n) (U : Fin d → Fin n → ModO K p)
    {s : (Fin d → ModO K p) → Vec K n} (hs : ∀ z, Probe hd U (s z) = z) :
    Exposes hd (lift U) s := by
  intro z i
  rw [project_map]
  simp only [lift,ModO.modO_rep]
  exact congrFun (hs z) i

theorem representatives (hd : d ≤ n) [Fintype (ModO K p)] (hp : p.Prime)
    (f : X → Vec K n) (hf : Function.Injective f)
    (hs : ∀ x j (σ : K →+* ℂ), ‖σ (f x j)‖ ≤ r)
    (hr : (2*r) ^ Module.finrank ℚ K < (p:ℝ))
    {η : ℝ} (hc : ((p:ℝ)^Module.finrank ℚ K)^d/Fintype.card X ≤ η) (he : η < 1/2) :
    ∃ (U : Fin d → Fin n → ModO K p) (s : (Fin d → ModO K p) → Vec K n)
      (b : (Fin d → ModO K p) → ℝ),
      Exposes hd (lift U) s ∧ (𝔼 z, b z) ≤ η ∧
      ∀ z, (b z = 0 ∧ ∃ x, s z = f x) ∨ (b z = 1 ∧ ∃ x y, s z = f x - f y) := by
  obtain ⟨U,hU⟩ := attain hd hp f hf hs hr
  let g := fun x => Probe hd U (f x)
  have h : 𝔼 z, Hashing.skip g z ≤ η := hU.trans hc
  have good (z : Fin d → ModO K p) :
      ∃ x, Probe hd U x = z ∧
        ((Hashing.skip g z = 0 ∧ ∃ i, x = f i) ∨
          (Hashing.skip g z = 1 ∧ ∃ i j, x = f i - f j)) := by
    by_cases hz : z ∈ Set.range g
    · obtain ⟨i,hi⟩ := hz
      exact ⟨f i,hi,Or.inl ⟨ite_eq_left (show z ∈ Set.range g from ⟨i,hi⟩),i,rfl⟩⟩
    obtain ⟨i,j,hij⟩ := Hashing.diff g (h.trans_lt he) z
    exact ⟨f i-f j,(probe_sub ..).trans hij,Or.inr ⟨ite_eq_right hz,i,j,rfl⟩⟩
  choose s hs hprop using good
  exact ⟨U,s,Hashing.skip g,expose hd U hs,h,hprop⟩


open OAI.NumberTheory.Beal.Width

theorem sub_power {B : ℝ} (hB : 0 ≤ B) (x y : Vec K n) :
    Width.power B (x-y) ≤ 2*(Width.power B x + Width.power B y) := by
  simp only [Width.power,← Finset.expect_add_distrib,Finset.mul_expect,Pi.sub_apply,map_sub]
  refine Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun σ _ => ?_
  set u := embO σ (x i)
  set v := embO σ (y i)
  have h : ‖u-v‖ + B ≤ (‖u‖+B) + (‖v‖+B) := by linarith [norm_sub_le u v]
  linarith only [(pow_le_pow_left₀ (by positivity) h 2).trans add_sq_le]

theorem power_top (hd : d ≤ n) [Fintype (ModO K p)] (hp : p.Prime)
    (f : X → Vec K n) (hf : Function.Injective f)
    (hs : ∀ x j (σ : K →+* ℂ), ‖σ (f x j)‖ ≤ r)
    (hr : (2*r) ^ Module.finrank ℚ K < (p:ℝ))
    {η : ℝ} (hc : ((p:ℝ)^Module.finrank ℚ K)^d/Fintype.card X ≤ η) (he : η < 1/2)
    {B R : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ r) (hR : ∀ x, Width.power B (f x) ≤ R^2) :
    ∃ (U : Fin d → Fin n → ModO K p) (s : (Fin d → ModO K p) → Vec K n),
      Exposes hd (lift U) s ∧ (∀ z j (σ : K →+* ℂ), ‖σ (s z j)‖ ≤ 2*r) ∧
      (𝔼 z, Width.power B (s z)) ≤ (1+3*η)*R^2 := by
  obtain ⟨U,s,b,hh,hb,h⟩ := representatives hd hp f hf hs hr hc he
  refine ⟨U,s,hh,?_,?_⟩
  · intro z j σ
    rcases h z with ⟨_,x,hx⟩ | ⟨_,x,y,hxy⟩
    · rw [hx];exact (hs x j σ).trans (by linarith)
    rw [hxy,Pi.sub_apply]
    change ‖σ ((f x j:K)-(f y j:K))‖ ≤ _
    rw [map_sub,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (hs x j σ) (hs y j σ))
  calc
    _ ≤ 𝔼 z, ((1+3*b z)*R^2) := by
      refine Finset.expect_le_expect fun z _ => ?_
      rcases h z with ⟨hb,x,hx⟩ | ⟨hb,x,y,hxy⟩
      · rw [hb,hx];simpa using hR x
      rw [hb,hxy]
      linarith only [sub_power hB (f x) (f y),hR x,hR y]
    _ ≤ _ := by
      rw [← Finset.expect_mul,Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect]
      gcongr


end Shear

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry

import ScalarFrameCarryBook
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


open Jets
variable {K P : Type} [Field K] [NumberField K] {n d N : ℕ}
    {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    {T : Finset P} {J : Sector}
    {δ : 𝓞 K} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

abbrev MatrixAt (K : Type) [Field K] (n : ℕ) := Vec K n →ₗ[𝓞 K] Vec K n

def rows (M : MatrixAt K n) (i j : Fin n) : 𝓞 K :=
  M (Pi.single j 1) i

omit [NumberField K] in
theorem row_action (M : MatrixAt K n) (x : Vec K n) (i : Fin n) :
    Shadow.lin (rows M i) x = M x i := by
  have hs : x = ∑ j, x j • (Pi.single j 1 : Vec K n) := by
    apply funext;intro k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  conv_rhs => rw [hs,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

variable (M : P → MatrixAt K n)

def implant [NeZero n] (δ : 𝓞 K) (C : Circuit K P n e weight I d T J) :
    Circuit K P n e weight I d T J := by
  induction C with
  | leaf l hw hi _ => exact .leaf l hw hi (rows (M l))
  | gate a he hd _ _ _ left right => exact .gate a he hd left right (Polynomial.residue n δ)

namespace Model
variable (A : Model K n δ R F)

def Descent [Finite F] [IsDomain R] (W : World L.series) (N : ℕ) (x : P → Data W K n) (h : ℝ)
    (C : Circuit K P n e weight I d T J) : W.Val (fun _ => A.s.Trunc N) → Prop := by
  let _ := A.s.finite_trunc N
  induction C with
  | leaf l _ _ _ => exact fun z => z = (fun i w => A.extraction N (M l (x l i w)))
  | @gate d _ _ a _ _ _ _ _ left right =>
    exact fun z => ∃ x y, left x ∧ right y ∧ W.Typed a.mid z ∧ W.At 0 z ∧
      W.Has (mask a.all a.mid (levelTop h d) (A.s.Trunc N)) (fun i w => x i w * y i w - z i w)

theorem descends [NeZero n] [Finite F] [IsDomain R]
    {x : P → Data W K n} {C : Circuit K P n e weight I d T J}
    {z : Data W K n} (hz : Term W x h (implant M δ C) z) (N : ℕ) :
    A.Descent M W N x h C (fun i w => A.extraction N (z i w)) := by
  let _ := A.s.finite_trunc N
  induction C generalizing z with
  | @leaf d J l hw hi D =>
    change z = (fun i w j => Shadow.lin (rows (M l) j) (x l i w)) at hz
    simp_rw [row_action] at hz
    subst z
    rfl
  | @gate d T U a he hd C D B left right =>
    obtain ⟨r,s,hr,hs,ht,h₀,hp⟩ := hz
    refine ⟨_,_,left hr,right hs,ht.map (fun _ => A.extraction N),
      h₀.map (fun _ => A.extraction N),?_⟩
    let t := fun i w => (Polynomial.residue n δ).prod (r i w) (s i w) - z i w
    have hm := send_vector (W:=W) (u:=t) (J:=output a) (t:=levelTop h d) (A.extraction N) hp
    change W.Has (mask a.all a.mid (levelTop h d) (A.s.Trunc N))
      (fun i w => A.extraction N (r i w) * A.extraction N (s i w) - A.extraction N (z i w))
    exact hm.congr (.of_forall fun i => funext fun w => by simp only [t,map_sub,A.multiply])


variable {Q Z X : Type} [Fintype Q] [Fintype Z] [Finite X] [Nonempty X]
  {A₀ : Env X} {x : Q → P → X → Vec K n} {H : Q → ℝ}
  (B : Factory K Z Q n e H weight I d T J)
  (hx : ∀ q l i, A₀.Typed (I l i) (fun w => x q l w i))

def start [NeZero n] (δ : 𝓞 K) : Factory K Z Q n e H weight I d T J :=
  { B with D := fun q => implant M δ (B.D q) }

theorem real_descent [NeZero n] [Finite F] [IsDomain R]
    (L : ScaledModel v κ) (W : World L.series)
    (z : W.Val (fun _ => ((start M B δ).run hx).work.Y))
    (hz : W.Sees ((((start M B δ).run hx).work.aux.scale 1).read L) z) (q : Q) (N : ℕ) :
    A.Descent M W N (fun l i w => x q l (((start M B δ).run hx).work.proj (z i w)))
      (H q) (B.D q) (fun i w => A.extraction N (((start M B δ).run hx).out q (z i w))) :=
  A.descends M (C:=B.D q) (((start M B δ).spec hx).2.1 L W z hz q (mem_univ _)) N


end Model

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry

namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
  {I J : Type} [Fintype I] [Fintype J] {n d : ℕ}
  {t b c h : ℝ} {g : Gradient} {C : Sector}

namespace Terms
variable {p : Terms I} {q : Terms J}
  {x : W.Val (fun _ => I → R)} {y : W.Val (fun _ => J → R)}
  {z : W.Val (fun _ => I × J → R)} {a : Angle}

theorem Ready.prefix {j : ℕ} (s : Slice R F j) (hx : Ready W g 0 p C x)
    (ht : t ≤ g.base-g.depth*g.slack-g.step*j) :
    W.At (up t) (fun i w => s.proj (p.total s.T (x i w))) := by
  let f := univ.filter (fun i => p.degree i ≤ j)
  have h : W.At (up t) (fun i w (k : ↥f) => x i w k.val) := by
    refine World.at_pi.mpr fun k => (hx.hot k.val).cool ?_
    have hkj : p.degree k.val ≤ j := (Finset.mem_filter.mp k.property).2
    have hk := mul_le_mul_of_nonneg_left (show (p.degree k.val:ℝ) ≤ j by exact_mod_cast hkj)
      (g.pos.trans g.pos')
    have hb : 0 ≤ if p.tail k.val then g.bonus else 0 := by split <;> [exact g.pos;exact le_rfl]
    have hu : t ≤ g.temp 0 (p.degree k.val) (p.tail k.val) := by
      simp only [Gradient.temp,Nat.cast_zero,sub_zero,pow_zero,mul_one]
      linarith only [hk,ht,hb]
    simpa using hu
  refine h.of_factors (.of_forall fun i u w he => ?_)
  simp only [total,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : p.degree k ≤ j
  · rw [show x i u k = x i w k from congrFun he ⟨k,Finset.mem_filter.mpr ⟨mem_univ _,hk⟩⟩]
  · simp only [s.drop (lt_of_not_ge hk)]

structure Rising (W : World L) (g : Gradient) (d n : ℕ) (p : Terms I)
    (B : Sector) (x : W.Val (fun _ => I → R)) : Prop extends Sample W B x where
  depth : d ≤ g.depth
  short : p.Short n
  cap : ∀ i, p.tail i = false → g.Capped d (n-p.degree i) false
  hot : ∀ i, p.tail i = false → W.At (up (g.temp d (n-p.degree i) false)) (fun r w => x r w i)

omit [Fintype I] [Fintype J] in
theorem Rising.gate [Finite R]
    (hx : Rising W g (d+1) n p a.left x) (hy : Rising W g (d+1) n q a.right y)
    (hz : Sample W a.mid z) (hh : g.base ≤ h)
    (hθ : a.η/2 * g.span ≤ g.slack) (hg : Gate W a x y z h) :
    Rising W g d (2*n) (p.join q) a.mid z := by
  have hd := Nat.le_of_succ_le hx.depth
  have hs (i : I) (j : J) (hi : p.tail i = false) (hj : q.tail j = false) :
      2*n - (p.degree i + q.degree j) = n-p.degree i + (n-q.degree j) := by
    have h₁ := hx.short i hi
    have h₂ := hy.short j hj
    omega
  refine ⟨hz,hd,short_join _ _ hx.short hy.short,?_,?_⟩
  · rintro ⟨i,j⟩ ht
    simp [join] at ht ⊢
    rw [hs i j ht.1 ht.2]
    exact g.capped_add (hx.cap i ht.1) (hy.cap j ht.2)
  rintro ⟨i,j⟩ ht
  simp [join] at ht
  simp only [join,hs i j ht.1 ht.2]
  have h₁ := hx.cap i ht.1
  have h₂ := hy.cap j ht.2
  refine hg.at_pair hx.toSample hy.toSample hz i j ?_ (g.midtemp a hθ h₁ h₂)
    (hx.hot i ht.1) (hy.hot j ht.2)
  exact (g.temp_bounds (g.capped_add h₁ h₂)).2.trans
    ((sub_le_self _ (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hd)) g.slack_pos)).trans hh)

theorem Rising.read (r : R →+* F) (hx : Rising W g 0 n p C x)
    (j : Fin n) (ht : t ≤ g.temp 0 (n-j.val) false) :
    W.At (up t) (fun i w => p.coeff j.val (r ∘ x i w)) := by
  have hz : W.At (up t) (fun i w (k : ↥(p.kept j.val)) => x i w k.val) := by
    refine World.at_pi.mpr fun k => ?_
    obtain ⟨he,hk⟩ := (Finset.mem_filter.mp k.property).2
    exact (hx.hot k.val hk).cool (by simpa [he] using ht)
  refine hz.of_factors (.of_forall fun i u w he => ?_)
  exact Finset.sum_congr rfl (fun k hk => congrArg r (congrFun he ⟨k,hk⟩))


theorem literal {j : ℕ} (s : Slice R F j) {y : W.Val (fun _ => R)}
    (hx : Ready W g 0 p C x) (ht : t ≤ g.base-g.depth*g.slack-g.step*j)
    (hy : Linked W C h y (fun i w => p.total s.T (x i w))) (hh : t ≤ h) :
    W.At (up t) (fun i w => s.proj (y i w)) := by
  have hs := (hy.map s.proj.toAddMonoidHom).close.cool
    (b:=up t) (by simpa using hh)
  exact (hs.add (hx.prefix s ht)).congr (.of_forall fun i => funext fun w => by simp)

theorem independent {r : R →+* F} {y : W.Val (fun _ => Fin n → F)}
    (hx : Rising W g 0 n p C x) (j : Fin n) (ht : t ≤ g.temp 0 (n-j.val) false)
    (hy : Linked W C h (fun i w => p.fieldEval r n (x i w)) y) (hh : t ≤ h) :
    W.At (up t) (fun i w => y i w j) :=
  (hy.map (Pi.evalAddMonoidHom _ j)).move hh (hx.read r j ht)

end Terms

namespace Uniform
variable [IsDomain R] (s : Uniform R F) {N : ℕ} {x : W.Val (fun _ => R)}

theorem rising_seed (hxn : W.Typed C x) (hx₀ : W.At 0 x)
    (hd : d ≤ g.depth) (hs : g.step*2^d*n = g.span)
    (hi : ∀ i : Fin n, W.At (up (g.base-g.span+g.step*2^d*i.val))
      (fun r w => s.parse (x r w) n i)) :
    Terms.Rising W g d n (leaf n) C (fun r w => s.series N n (x r w)) := by
  have hδ : 0 ≤ (g.depth-(d:ℝ))*g.slack :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hd)) g.slack_pos
  refine ⟨⟨hxn.map (fun _ => s.series N n),hx₀.map (fun _ => s.series N n)⟩,
    hd,leaf_short n,?_,?_⟩
  · rintro (_|i) ht
    · cases ht
    refine ⟨le_trans ?_ hs.le,fun h => by cases h⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n i.val)
      (mul_nonneg (g.pos.trans g.pos') (by positivity))
  rintro (_|i) ht
  · cases ht
  refine ((hi i).map (fun _ x => s.cut N (s.lift x))).cool ?_
  simp [Gradient.temp,leaf,Nat.cast_sub i.isLt.le]
  linarith only [hδ,hs]

end Uniform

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

open Matrix Real

theorem coordinate_bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : 𝓞 K) (W : ℝ), (∀ σ : K →+* ℂ, ‖σ x‖ ≤ W) →
      ∀ i, |((RingOfIntegers.basis K).equivFun x i : ℝ)| ≤ C*W := by
  let A := (basisMatrix K).transpose⁻¹
  obtain ⟨C,hC⟩ := Finite.exists_le (fun i => ∑ j, ‖A i j‖)
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro x W hx i
  let k := (equivReindex K).symm i
  have he : A.mulVec (fun σ : K →+* ℂ => σ x) k =
      ((RingOfIntegers.basis K).equivFun x i : ℂ) := by
    have hh := inverse_basisMatrix_mulVec_eq_repr x k
    rw [Module.Basis.repr_reindex_apply] at hh
    simpa [k,NumberField.integralBasis_repr_apply,Module.Basis.equivFun_apply] using hh
  have hW := le_trans (norm_nonneg _) (hx Classical.ofNonempty)
  rw [← Complex.norm_intCast,← he,mulVec,dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, ‖A k j‖*W := Finset.sum_le_sum (fun j _ => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _)))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((hC k).trans (le_max_right ..)) hW

theorem radius_control (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {X : Type} [Finite X] {m : ℕ} (f : X → Vec K m) (W : ℝ),
      (∀ x i (σ : K →+* ℂ), ‖σ (f x i)‖ ≤ exp W) →
      Shadow.radius (RingOfIntegers.basis K) f ≤ D + max 0 W := by
  obtain ⟨C,hC,h⟩ := coordinate_bound K
  refine ⟨log C,log_nonneg hC,?_⟩
  intro X _ m f W hw
  apply Shadow.radius_le _ _ (add_nonneg (log_nonneg hC) (le_max_left ..))
  intro x i j
  rw [exp_add,exp_log (lt_of_lt_of_le zero_lt_one hC)]
  exact h _ _ (fun σ => (hw x i σ).trans (exp_le_exp.mpr (le_max_right ..))) j


end
end Erdos137.Scalar.Frame.Cold.Prior.Carry

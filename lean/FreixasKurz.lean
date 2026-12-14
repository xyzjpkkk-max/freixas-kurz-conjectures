import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# The critical threshold of simple games

A certificate is a nonnegative weight vector giving every winner weight at
least one and every loser weight at most the stated threshold.
-/

open Finset
open scoped BigOperators

namespace FreixasKurz

abbrev Coalition (n : ℕ) := Finset (Fin n)
abbrev Weights (n : ℕ) := Fin n → ℝ

structure Game (n : ℕ) where
  Wins : Coalition n → Prop
  monotone : ∀ ⦃S T⦄, S ⊆ T → Wins S → Wins T
  empty_loses : ¬ Wins ∅
  univ_wins : Wins univ

noncomputable section

variable {n : ℕ}

def indicator (s : Coalition n) (i : Fin n) : ℝ :=
  if i ∈ s then 1 else 0

def weight (p : Weights n) (s : Coalition n) : ℝ := ∑ i ∈ s, p i

def dot (p q : Weights n) : ℝ := ∑ i, p i * q i

def sq (p : Weights n) : ℝ := dot p p

def Certificate (G : Game n) (t : ℝ) : Prop :=
  ∃ p : Weights n, (∀ i, 0 ≤ p i) ∧
    (∀ W, G.Wins W → 1 ≤ weight p W) ∧
    (∀ L, ¬ G.Wins L → weight p L ≤ t)

def alpha (G : Game n) : ℝ := sInf {t | Certificate G t}

theorem winner_nonempty (G : Game n) {W} (hW : G.Wins W) : W.Nonempty := by
  by_contra! h
  exact G.empty_loses (h ▸ hW)

theorem thresholds_nonempty (G : Game n) : {t | Certificate G t}.Nonempty := by
  refine ⟨(n : ℝ), fun _ => 1, fun _ => zero_le_one, ?_, ?_⟩
  · intro W hw
    simpa [weight] using (show (1 : ℝ) ≤ W.card by exact_mod_cast (winner_nonempty G hw).card_pos)
  · intro L _
    simpa [weight] using (show (L.card : ℝ) ≤ n by
      exact_mod_cast (show L.card ≤ n by simpa using card_le_univ L))

theorem thresholds_bddBelow (G : Game n) : BddBelow {t | Certificate G t} := by
  refine ⟨0, ?_⟩
  rintro t ⟨p, hp, hw, hl⟩
  simpa [weight] using hl ∅ G.empty_loses

theorem alpha_le {G : Game n} {t : ℝ} (h : Certificate G t) : alpha G ≤ t :=
  csInf_le (thresholds_bddBelow G) h

theorem le_alpha {G : Game n} {t : ℝ} (h : ∀ u, Certificate G u → t ≤ u) :
    t ≤ alpha G := le_csInf (thresholds_nonempty G) h

theorem dot_indicator (p : Weights n) (W : Coalition n) :
    dot p (indicator W) = weight p W := by
  classical
  simp [dot, indicator, weight]

theorem dot_comm (p q : Weights n) : dot p q = dot q p := by
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem dot_sub (p q r : Weights n) : dot p (q - r) = dot p q - dot p r := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

theorem dot_nonneg {p q : Weights n} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    0 ≤ dot p q := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hq i)

theorem indicator_nonneg (W : Coalition n) (i : Fin n) : 0 ≤ indicator W i := by
  unfold indicator
  split <;> norm_num

abbrev Winners (G : Game n) := {W : Coalition n // G.Wins W}
abbrev Losers (G : Game n) := {L : Coalition n // ¬ G.Wins L}

variable (G : Game n)

local instance : DecidablePred G.Wins := Classical.decPred _

abbrev Distribution (ι : Type*) [Fintype ι] := ↥(stdSimplex ℝ ι)

def average {ι : Type*} [Fintype ι] (m : Distribution ι) (f : ι → ℝ) : ℝ :=
  ∑ a, m.val a * f a

theorem average_mono {ι : Type*} [Fintype ι] (m : Distribution ι) {f g : ι → ℝ}
    (h : ∀ a, f a ≤ g a) : average m f ≤ average m g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (m.property.1 a)

@[simp] theorem average_const {ι : Type*} [Fintype ι] (m : Distribution ι) (c : ℝ) :
    average m (fun _ => c) = c := by
  rw [average, ← Finset.sum_mul, m.property.2, one_mul]

def marginal {ι : Type*} [Fintype ι] (m : Distribution ι) (s : ι → Coalition n) :
    Weights n := fun i => average m (fun a => indicator (s a) i)

theorem marginal_nonneg {ι : Type*} [Fintype ι] (m : Distribution ι) (s : ι → Coalition n)
    (i : Fin n) : 0 ≤ marginal m s i := by
  simpa only [average_const] using
    (average_mono m (f := fun _ => 0) (fun a => indicator_nonneg (s a) i))

theorem marginal_le_one {ι : Type*} [Fintype ι] (m : Distribution ι) (s : ι → Coalition n)
    (i : Fin n) : marginal m s i ≤ 1 := by
  simpa only [average_const] using
    (average_mono m (g := fun _ => 1) (fun a => by unfold indicator; split <;> norm_num))

theorem dot_marginal {ι : Type*} [Fintype ι] (m : Distribution ι) (s : ι → Coalition n)
    (p : Weights n) : dot p (marginal m s) = average m (fun a => weight p (s a)) := by
  simp only [dot, marginal, average, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← dot_indicator, dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! A finite convex hull is the image of the probability simplex. -/
theorem hull_eq_distributions {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (f : ι → E) :
    convexHull ℝ (Set.range f) = Set.range (fun m : Distribution ι => ∑ a, m.val a • f a) := by
  classical
  let F : (ι → ℝ) →ₗ[ℝ] E := ∑ a, (LinearMap.proj (R := ℝ) a).smulRight (f a)
  have eval (w : ι → ℝ) : F w = ∑ a, w a • f a := by simp [F, LinearMap.sum_apply]
  have basis (a : ι) : F (Pi.single a 1) = f a := by
    rw [eval, Finset.sum_eq_single a] <;> simp_all
  have hb : F '' Set.range (fun a : ι => Pi.single a (1 : ℝ)) = Set.range f := by
    rw [← Set.range_comp, show (⇑F ∘ fun a : ι => Pi.single a (1 : ℝ)) = f from funext basis]
  rw [← hb, ← LinearMap.image_convexHull, convexHull_rangle_single_eq_stdSimplex]
  ext y
  simp only [Set.mem_image, Set.mem_range, eval, Subtype.exists]
  tauto

theorem compact_hull {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (f : ι → E) :
    IsCompact (convexHull ℝ (Set.range f)) := by
  rw [hull_eq_distributions]
  letI : CompactSpace (Distribution ι) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ ι)
  apply isCompact_range
  exact continuous_finset_sum _ fun a _ =>
    ((continuous_apply a).comp continuous_subtype_val).smul continuous_const

private theorem sq_eq_sum (p : Weights n) : sq p = ∑ i, (p i)^2 := by
  simp [sq, dot, pow_two]

theorem projection_weights :
    ∃ (p : Weights n) (m : Winners G → ℝ),
      (∀ i, 0 ≤ p i) ∧ (∀ W : Winners G, 1 ≤ weight p W.val) ∧
      (∀ W, 0 ≤ m W) ∧ (∀ W, 0 < m W → weight p W.val = 1) ∧
      (∀ i, p i = ∑ W, m W * indicator W.val i) ∧ sq p = ∑ W, m W := by
  classical
  let f (W : Winners G) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (indicator W.val)
  let K := convexHull ℝ (Set.range f)
  have hK : IsCompact K := compact_hull f
  obtain ⟨z, hz, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (K := K) (u := 0) ⟨f ⟨univ, G.univ_wins⟩, subset_convexHull ℝ _ ⟨_, rfl⟩⟩
    hK.isComplete (convex_convexHull ℝ _)
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) hz).mp hmin
  obtain ⟨m, hm⟩ := (show z ∈ Set.range (fun m : Distribution (Winners G) => ∑ a, m.val a • f a) by
    rw [← hull_eq_distributions]; exact hz)
  let y := marginal m (fun (W : Winners G) => W.val)
  have hy (i : Fin n) : z i = y i := by
    rw [← hm]
    simp [y, marginal, average, f, WithLp.ofLp_sum]
  have hW (W : Winners G) : sq y ≤ weight y W.val := by
    have h := hproj (f W) (subset_convexHull ℝ _ ⟨W, rfl⟩)
    simp only [zero_sub, inner_neg_left, inner_sub_right, PiLp.inner_apply, hy, f] at h
    change -(∑ x, indicator W.val x * y x) - -(∑ x, y x * y x) ≤ 0 at h
    rw [← dot_indicator, dot_comm y, dot, sq, dot]
    linarith
  have hmass : 1 ≤ weight y (univ : Coalition n) := by
    rw [← dot_indicator, dot_comm, dot_marginal]
    simpa using (average_mono m (f := fun _ => 1) (fun W => by
      simpa [weight, indicator] using
        (show (1 : ℝ) ≤ W.val.card by exact_mod_cast (winner_nonempty G W.property).card_pos)))
  have hr : 0 < sq y := by
    rw [sq_eq_sum]
    by_contra! h
    have hz' : ∑ i, (y i)^2 = 0 := le_antisymm h (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    have hh i := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (y i))).mp hz' i (mem_univ i)
    have hzero : y = 0 := funext (fun i => by have := hh i; simpa using this)
    simp [hzero, weight] at hmass
    linarith
  have htight (W : Winners G) (hpos : 0 < m.val W) : weight y W.val = sq y := by
    have he := dot_marginal m (fun (W : Winners G) => W.val) y
    change sq y = average m (fun W => weight y W.val) at he
    have hz' : ∑ A, m.val A * (weight y A.val - sq y) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, m.property.2, one_mul]
      rw [average] at he
      linarith
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun A _ => mul_nonneg (m.property.1 A) (sub_nonneg.mpr (hW A)))).mp hz' W (mem_univ W)
    rcases mul_eq_zero.mp h with h0 | h0
    · linarith
    · linarith
  let p : Weights n := fun i => y i / sq y
  have hpW (W : Winners G) : weight p W.val = weight y W.val / sq y := by
    simp [p, weight, Finset.sum_div]
  refine ⟨p, fun W => m.val W / sq y, fun i => div_nonneg (marginal_nonneg m _ i) hr.le,
    fun W => ?_, fun W => div_nonneg (m.property.1 W) hr.le, fun W hw => ?_, fun i => ?_, ?_⟩
  · rw [hpW, le_div_iff₀ hr, one_mul]; exact hW W
  · rw [hpW, htight W ((div_pos_iff_of_pos_right hr).mp hw), div_self hr.ne']
  · simp [p, y, marginal, average, Finset.sum_div, div_mul_eq_mul_div]
  · change sq p = _
    simp only [sq, dot, p, div_mul_div_comm, ← Finset.sum_div, m.property.2]
    field_simp [hr.ne']

private theorem weight_multipliers {m : Winners G → ℝ} {p : Weights n}
    (hp : ∀ i, p i = ∑ W, m W * indicator W.val i) (L : Coalition n) :
    weight p L = ∑ W, m W * ((L ∩ W.val).card : ℝ) := by
  classical
  simp only [weight, hp, Finset.sum_comm (s := L), ← Finset.mul_sum]
  have rule (W : Winners G) : (∑ i ∈ L, indicator W.val i) = ((L ∩ W.val).card : ℝ) := by
    simp [indicator]
  simp only [rule]

private theorem sq_weight_le (d : Weights n) (S : Coalition n) :
    (weight d S)^2 ≤ (S.card : ℝ) * sq d := by
  rw [sq_eq_sum]
  exact (sq_sum_le_card_mul_sum_sq (s := S) (f := d)).trans
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _))
      (Nat.cast_nonneg _))

private theorem sq_signed_le (d : Weights n) (L : Coalition n) :
    (weight d Lᶜ - weight d L)^2 ≤ (n : ℝ) * sq d := by
  classical
  let e : Weights n := fun i => if i ∈ L then -d i else d i
  have he : weight e univ = weight d Lᶜ - weight d L := by
    simp [e, weight, Finset.sum_ite, Finset.filter_not, sub_eq_add_neg,
      ← Finset.sum_add_sum_compl L d]
    exact add_comm _ _
  have hs : sq e = sq d := by
    rw [sq_eq_sum, sq_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp [e]; split <;> ring
  simpa [he, hs] using sq_weight_le e univ

private theorem distance_identity (p : Weights n) (d : Weights n)
    (hd : ∀ i, d i = p i - 1/2) :
    weight p univ - sq p = (n : ℝ)/4 - sq d := by
  have h : (∑ i : Fin n, (1/4 : ℝ)) = (n : ℝ)/4 := by simp; ring
  rw [weight, sq_eq_sum, sq_eq_sum, ← h, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hd]; ring

private theorem small_distance_pairs {p d : Weights n} (hd : ∀ i, d i = p i - 1/2)
    (hD : sq d < 1/12) {W : Coalition n} (hne : W.Nonempty) (hW : weight p W = 1) :
    W.card = 2 := by
  have h := sq_weight_le d W
  have hsum : weight d W = 1 - (W.card : ℝ)/2 := by
    simp [weight, hd, Finset.sum_sub_distrib, div_eq_mul_inv]
    exact hW
  rw [hsum] at h
  have hk : (0 : ℝ) < W.card := by exact_mod_cast hne.card_pos
  have hstrict := mul_lt_mul_of_pos_left hD hk
  by_contra h2
  rcases (show W.card = 1 ∨ 3 ≤ W.card by have := hne.card_pos; omega) with h1 | h3
  · norm_num [h1] at hstrict h
    linarith
  · have h3' : (3 : ℝ) ≤ W.card := by exact_mod_cast h3
    nlinarith [mul_nonneg (sub_nonneg.mpr h3') (show (0 : ℝ) ≤ (W.card : ℝ) - 4/3 by linarith)]

private theorem losing_bound_for_projection {p : Weights n} {m : Winners G → ℝ}
    (hm : ∀ W, 0 ≤ m W) (ht : ∀ W, 0 < m W → weight p W.val = 1)
    (hp : ∀ i, p i = ∑ W, m W * indicator W.val i) (hs : sq p = ∑ W, m W)
    (L : Coalition n) (hL : ¬ G.Wins L) :
    weight p L ≤ (n : ℝ)/4 ∧
      (Odd n → 3 ≤ n → weight p L ≤ (n : ℝ)/4 - 1/(4*(n : ℝ))) := by
  classical
  let d : Weights n := fun i => p i - 1/2
  let D := sq d
  let δ := weight p Lᶜ - sq p
  have hDn : 0 ≤ D := by
    rw [show D = sq d by rfl, sq_eq_sum]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hδ : 0 ≤ δ := by
    apply sub_nonneg.mpr
    rw [hs, weight_multipliers G hp]
    apply Finset.sum_le_sum
    intro W _
    have hn : (Lᶜ ∩ W.val).Nonempty := by
      by_contra hh
      apply hL
      apply G.monotone _ W.property
      intro i hi
      by_contra hnot
      exact hh ⟨i, mem_inter.mpr ⟨by simpa, hi⟩⟩
    have hh : (1 : ℝ) ≤ (Lᶜ ∩ W.val).card := by exact_mod_cast hn.card_pos
    simpa using mul_le_mul_of_nonneg_left hh (hm W)
  have hsplit : weight p Lᶜ + weight p L = weight p univ := by
    simpa [weight, add_comm] using (Finset.sum_add_sum_compl L p : _)
  have hid := distance_identity p d (fun _ => rfl)
  have hPL : weight p L = (n : ℝ)/4 - D - δ := by dsimp [D, δ]; linarith
  refine ⟨by linarith, ?_⟩
  intro hodd hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < n := by linarith
  have h4 : (1 : ℝ)/(4*n) ≤ 1/12 := by
    apply one_div_le_one_div_of_le <;> linarith
  by_contra! hcontra
  have hsum : D + δ < 1/(4*(n : ℝ)) := by linarith
  have hpair (W : Winners G) (hpos : 0 < m W) : W.val.card = 2 :=
    small_distance_pairs (fun _ => rfl) (by change D < _; linarith)
      (winner_nonempty G W.property) (ht W hpos)
  have hmass : weight p (univ : Coalition n) = 2 * sq p := by
    rw [weight_multipliers G hp, hs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro W _
    rcases (hm W).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp [hpair W hpos, mul_comm]
  have hlinear (S : Coalition n) : weight d S = weight p S - (S.card : ℝ)/2 := by
    simp [weight, d, Finset.sum_sub_distrib, div_eq_mul_inv]
  have hcard : (Lᶜ.card : ℝ) + (L.card : ℝ) = n := by
    have h := card_le_univ L
    exact_mod_cast (show Lᶜ.card + L.card = n by simp [Finset.card_compl]; simp at h; omega)
  have hsgn : weight d Lᶜ - weight d L = 2*δ + (L.card : ℝ) - (n : ℝ)/2 := by
    rw [hlinear, hlinear]
    dsimp [δ]; linarith
  have hc := sq_signed_le d L
  rw [hsgn] at hc
  change _ ≤ (n : ℝ) * D at hc
  have hnD : (n : ℝ) * (D + δ) < 1/4 := by
    have hh := mul_lt_mul_of_pos_left hsum hp0
    have he : (n : ℝ) * (1/(4*(n : ℝ))) = 1/4 := by field_simp
    rwa [he] at hh
  have hδsmall : δ < 1/4 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ 4*n)
    linarith
  have hpar : (L.card : ℝ) - (n : ℝ)/2 ≤ -1/2 ∨ 1/2 ≤ (L.card : ℝ) - (n : ℝ)/2 := by
    obtain ⟨k,hk⟩ := hodd
    rcases le_or_gt L.card k with ha | ha
    · left
      have h1 : (L.card : ℝ) ≤ k := by exact_mod_cast ha
      have h2 : (n : ℝ) = 2*k+1 := by exact_mod_cast (show n = 2*k+1 by omega)
      linarith
    · right
      have h1 : (k : ℝ) + 1 ≤ L.card := by exact_mod_cast ha
      have h2 : (n : ℝ) = 2*k+1 := by exact_mod_cast (show n = 2*k+1 by omega)
      linarith
  rcases hpar with hh | hh
  · have hsq : (1/2-2*δ)^2 ≤ (2*δ + (L.card : ℝ) - (n : ℝ)/2)^2 := by
      exact sq_le_sq₀ (by linarith : 0 ≤ 1/2-2*δ) (by linarith : 0 ≤ -(2*δ + (L.card : ℝ) - (n : ℝ)/2)) |>.mpr
        (by linarith) |>.trans_eq (neg_sq _)
    nlinarith [mul_nonneg hδ (show 0 ≤ (n : ℝ)-2 by linarith), sq_nonneg δ]
  · have hsq : (1/2 : ℝ)^2 ≤ (2*δ + (L.card : ℝ) - (n : ℝ)/2)^2 :=
      (sq_le_sq₀ (by norm_num) (by linarith)).mpr (by linarith)
    nlinarith [mul_nonneg hp0.le hδ]

/-- The upper bound proved by the projection and parity argument, for both parities. -/
theorem projection_upper (G : Game n) :
    Certificate G ((n : ℝ)/4) ∧
      (Odd n → 3 ≤ n → Certificate G ((n : ℝ)/4 - 1/(4*(n : ℝ)))) := by
  classical
  obtain ⟨p, m, hp, hw, hm, ht, he, hs⟩ := projection_weights G
  have hL := losing_bound_for_projection G hm ht he hs
  exact ⟨⟨p,hp, fun W h => hw ⟨W,h⟩, fun L h => (hL L h).1⟩,
    fun ho hn => ⟨p,hp,fun W h => hw ⟨W,h⟩,fun L h => (hL L h).2 ho hn⟩⟩

/-! Separation gives the dual alternative with both sides normalized to mass one. -/
theorem dual_of_no_certificate {t : ℝ} (ht : 0 < t) (h : ¬ Certificate G t) :
    ∃ (μ : Distribution (Losers G)) (ν : Distribution (Winners G)),
      ∀ i, t * marginal ν Subtype.val i ≤ marginal μ Subtype.val i := by
  classical
  let pair (a : Losers G × Winners G) : Weights n :=
    fun i => indicator a.1.val i - t * indicator a.2.val i
  let K := convexHull ℝ (Set.range pair)
  let C : Set (Weights n) := Set.Ici 0
  have hmeet : ¬ Disjoint K C := by
    intro hdis
    obtain ⟨f, u, v, hbelow, huv, habove⟩ :=
      geometric_hahn_banach_compact_closed (convex_convexHull ℝ _) (compact_hull pair)
        (convex_Ici 0) isClosed_Ici hdis
    let p : Weights n := fun i => f (Pi.single i 1)
    have hv : v < 0 := by simpa using habove 0 (Set.mem_Ici.mpr (le_refl 0))
    have eval (x : Weights n) : f x = dot p x := by
      conv_lhs => rw [pi_eq_sum_univ x, map_sum]
      unfold dot
      apply Finset.sum_congr rfl
      intro i _
      change f (x i • (if i = · then 1 else 0 : Weights n)) = _
      rw [map_smul]
      have he : (fun j : Fin n => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
        ext j
        by_cases hij : i = j
        · subst j; simp
        · simp [hij, Ne.symm hij]
      rw [he]
      exact mul_comm _ _
    have hp (i : Fin n) : 0 ≤ p i := by
      by_contra! hneg
      let x : Weights n := Pi.single i ((v-1)/p i)
      have hx : x ∈ C := fun j => by
        classical
        by_cases hji : i = j
        · subst j
          simpa [x] using (div_nonneg_iff.mpr (Or.inr ⟨by linarith, hneg.le⟩) : 0 ≤ (v-1)/p i)
        · simp [x, Ne.symm hji]
      have hf := habove x hx
      rw [eval, dot] at hf
      rw [Finset.sum_eq_single i] at hf
      · simp only [x, Pi.single_eq_same] at hf
        have ee : p i * ((v-1)/p i) = v-1 := by field_simp [hneg.ne]
        linarith
      · intro j _ hji
        simp [x, hji]
      · simp
    have hr (L : Losers G) (W : Winners G) : weight p L.val < t * weight p W.val := by
      have hh := hbelow (pair (L,W)) (subset_convexHull ℝ _ ⟨(L,W),rfl⟩)
      rw [eval] at hh
      have he : dot p (pair (L,W)) = weight p L.val - t * weight p W.val := by
        simp only [dot, pair, mul_sub, sum_sub_distrib]
        rw [← dot_indicator, ← dot_indicator, dot, dot, Finset.mul_sum]
        congr 1
        apply sum_congr rfl
        intro i _
        ring
      rw [he] at hh
      linarith
    let W0 : Winners G := ⟨univ,G.univ_wins⟩
    obtain ⟨W, _, hW⟩ := Finset.exists_min_image (univ : Finset (Winners G))
      (fun A => weight p A.val) ⟨W0, mem_univ _⟩
    let a := weight p W.val
    have ha : 0 < a := by
      have hh := hr ⟨∅,G.empty_loses⟩ W
      simpa [weight, ht] using hh
    let q : Weights n := fun i => p i / a
    have hq (S : Coalition n) : weight q S = weight p S / a := by simp [weight, q, sum_div]
    apply h
    refine ⟨q, fun i => div_nonneg (hp i) ha.le, fun S hs => ?_, fun S hs => ?_⟩
    · rw [hq, le_div_iff₀ ha, one_mul]
      exact hW ⟨S,hs⟩ (mem_univ _)
    · rw [hq, div_le_iff₀ ha]
      exact (hr ⟨S,hs⟩ W).le
  obtain ⟨z,hz,hpos⟩ := Set.not_disjoint_iff.mp hmeet
  obtain ⟨m,hm⟩ := (show z ∈ Set.range (fun m : Distribution (Losers G × Winners G) =>
      ∑ a, m.val a • pair a) by rw [← hull_eq_distributions]; exact hz)
  let μ (L : Losers G) := ∑ W : Winners G, m.val (L,W)
  let ν (W : Winners G) := ∑ L : Losers G, m.val (L,W)
  have hμ : μ ∈ stdSimplex ℝ (Losers G) := by
    refine ⟨fun L => sum_nonneg fun W _ => m.property.1 _, ?_⟩
    simpa [μ, Fintype.sum_prod_type] using m.property.2
  have hν : ν ∈ stdSimplex ℝ (Winners G) := by
    refine ⟨fun W => sum_nonneg fun L _ => m.property.1 _, ?_⟩
    rw [show (∑ W, ν W) = ∑ L, ∑ W, m.val (L,W) by exact sum_comm]
    simpa [Fintype.sum_prod_type] using m.property.2
  refine ⟨⟨μ,hμ⟩,⟨ν,hν⟩,fun i => sub_nonneg.mp ?_⟩
  have hz' : 0 ≤ z i := hpos i
  rw [← hm] at hz'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pair, mul_sub,
    sum_sub_distrib, Fintype.sum_prod_type] at hz'
  have h1 : (∑ L : Losers G, ∑ W : Winners G, m.val (L,W) * indicator L.val i) =
      ∑ L : Losers G, μ L * indicator L.val i := by simp only [μ, sum_mul]
  have h2 : (∑ L : Losers G, ∑ W : Winners G, m.val (L,W) * (t * indicator W.val i)) =
      t * ∑ W : Winners G, ν W * indicator W.val i := by
    rw [sum_comm, Finset.mul_sum]
    simp only [ν, sum_mul, Finset.mul_sum]
    exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => by ring)
  simpa only [marginal, average, h1, h2] using hz'

/-- Players of a complete game are numbered in decreasing order of desirability. -/
def OrderedComplete (G : Game n) : Prop :=
  ∀ (S : Coalition n) (i j : Fin n), i ≤ j → i ∉ S → j ∉ S →
    G.Wins (insert j S) → G.Wins (insert i S)

private theorem replace_into (hc : OrderedComplete G) (L : Coalition n) :
    ∀ (k : ℕ) (W A : Coalition n), (W \ L).card = k → A ⊆ L \ W →
    (W \ L).card ≤ A.card → (∀ i ∈ A, ∀ j ∈ W \ L, i ≤ j) → G.Wins W → G.Wins L := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W A hk hA hs hord hw
    by_cases hWL : W ⊆ L
    · exact G.monotone hWL hw
    obtain ⟨j,hj⟩ : (W \ L).Nonempty := by
      exact nonempty_iff_ne_empty.mpr (fun h => hWL (sdiff_eq_empty_iff_subset.mp h))
    obtain ⟨i,hi⟩ : A.Nonempty := card_pos.mp (lt_of_lt_of_le (card_pos.mpr ⟨j,hj⟩) hs)
    have hiL := mem_sdiff.mp (hA hi)
    have hjW := mem_sdiff.mp hj
    let V := insert i (W.erase j)
    have hV : G.Wins V := by
      apply hc _ i j (hord i hi j hj) (fun h => hiL.2 (mem_of_mem_erase h)) (by simp)
      rwa [insert_erase hjW.1]
    have hdiff : V \ L = (W \ L).erase j := by
      ext x
      by_cases hxi : x = i
      · subst x; simp [hiL.1]
      · simp [V, hxi, and_assoc]
    have hcard : (V \ L).card < k := by rw [hdiff, card_erase_of_mem hj, ← hk]; exact Nat.sub_lt (card_pos.mpr ⟨j,hj⟩) (by omega)
    refine ih (V \ L).card hcard V (A.erase i) rfl ?_ ?_ ?_ hV
    · intro x hx
      have h := mem_erase.mp hx
      have hx' := mem_sdiff.mp (hA h.2)
      exact mem_sdiff.mpr ⟨hx'.1,by simp [V,h.1,hx'.2]⟩
    · rw [hdiff, card_erase_of_mem hj, card_erase_of_mem hi]
      omega
    · intro x hx y hy
      rw [hdiff] at hy
      exact hord x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)

def initialSegment (i : Fin n) : Coalition n := univ.filter (· ≤ i)

def top (W : Winners G) : Fin n := W.val.min' (winner_nonempty G W.property)

theorem top_mem (W : Winners G) : top G W ∈ W.val := min'_mem _ _

theorem top_le (W : Winners G) {j : Fin n} (hj : j ∈ W.val) : top G W ≤ j := min'_le _ _ hj

/-- The exchange lemma, in strict cardinality form. -/
theorem exchange (hc : OrderedComplete G) (L : Losers G) (W : Winners G) :
    (L.val ∩ initialSegment (top G W)).card + (L.val ∩ W.val.erase (top G W)).card < W.val.card := by
  let m := top G W
  let A := L.val ∩ initialSegment m
  let B := L.val ∩ W.val.erase m
  have hAm : A ∩ W.val = if m ∈ L.val then {m} else ∅ := by
    ext i
    by_cases h : m ∈ L.val
    · simp only [h, if_true, A, mem_inter, initialSegment, mem_filter, mem_univ, true_and,
        mem_singleton]
      constructor
      · rintro ⟨⟨hi, hle⟩, hW⟩; exact le_antisymm hle (top_le G W hW)
      · intro hi
        subst i
        exact ⟨⟨h,le_rfl⟩,top_mem G W⟩
    · simp [h,A,initialSegment,mem_inter]
      intro hi hle hW
      have he : i = m := le_antisymm hle (top_le G W hW)
      exact h (he ▸ hi)
  have hBm : W.val ∩ L.val = if m ∈ L.val then insert m B else B := by
    ext i
    by_cases h : m ∈ L.val <;> by_cases hi : i = m
    · subst i; simp [h, top_mem, m]
    · simp [h,hi,B,and_comm]
    · subst i; simp [h,B]
    · simp [h,hi,B,and_comm]
  have hmB : m ∉ B := by simp [B]
  have hcard : (A ∩ W.val).card + B.card = (W.val ∩ L.val).card := by
    rw [hAm,hBm]
    split <;> simp [hmB,card_insert_of_notMem,add_comm]
  by_contra! h
  change W.val.card ≤ A.card + B.card at h
  have hD := card_sdiff_add_card_inter W.val L.val
  have hA := card_sdiff_add_card_inter A W.val
  apply L.property
  refine replace_into G hc L.val (W.val \ L.val).card W.val (A \ W.val) rfl ?_ (by omega) ?_ W.property
  · intro i hi
    exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hi).1).1,(mem_sdiff.mp hi).2⟩
  · intro i hi j hj
    have h1 : i ≤ m := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hi).1).2).2
    exact h1.trans (top_le G W (mem_sdiff.mp hj).1)

private theorem average_weight {ι : Type*} [Fintype ι] (m : Distribution ι)
    (f : ι → Weights n) (S : Coalition n) :
    average m (fun a => weight (f a) S) = weight (fun i => average m (fun a => f a i)) S := by
  simp only [average, weight, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem weight_indicator (S T : Coalition n) :
    weight (indicator S) T = ((T ∩ S).card : ℝ) := by simp [weight, indicator]

private theorem average_add {ι : Type*} [Fintype ι] (m : Distribution ι) (f g : ι → ℝ) :
    average m (fun a => f a + g a) = average m f + average m g := by
  simp only [average, mul_add, sum_add_distrib]

private theorem average_sub {ι : Type*} [Fintype ι] (m : Distribution ι) (f g : ι → ℝ) :
    average m (fun a => f a - g a) = average m f - average m g := by
  simp only [average, mul_sub, sum_sub_distrib]

private theorem average_mul {ι : Type*} [Fintype ι] (m : Distribution ι) (c : ℝ) (f : ι → ℝ) :
    average m (fun a => c * f a) = c * average m f := by
  simp only [average, Finset.mul_sum, mul_left_comm]

private theorem average_flip {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Distribution ι) (r : Distribution κ) (f : ι → κ → ℝ) :
    average m (fun i => average r (f i)) = average r (fun j => average m (fun i => f i j)) := by
  simp only [average, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl fun i _ => by ring)

private theorem weight_sub (p q : Weights n) (S : Coalition n) :
    weight (p-q) S = weight p S - weight q S := by simp [weight, sum_sub_distrib]

private theorem weight_one (S : Coalition n) : weight 1 S = S.card := by
  simp [weight]

/-- The dual averaging estimate behind the complete-game bound. -/
theorem dual_complete_bound (hc : OrderedComplete G) {t : ℝ} (ht : 0 < t)
    (μ : Distribution (Losers G)) (ν : Distribution (Winners G))
    (hdual : ∀ i, t * marginal ν Subtype.val i ≤ marginal μ Subtype.val i) :
    2*t^2 + t ≤ (n : ℝ) := by
  classical
  let x : Weights n := marginal μ Subtype.val
  let y : Weights n := marginal ν Subtype.val
  let y₀ : Weights n := marginal ν (fun W => {top G W})
  let y₁ : Weights n := marginal ν (fun W => W.val.erase (top G W))
  have hx0 (i) : 0 ≤ x i := marginal_nonneg μ _ i
  have hx1 (i) : x i ≤ 1 := marginal_le_one μ _ i
  have hy0 (i) : 0 ≤ y₀ i := marginal_nonneg ν _ i
  have hy1 (i) : 0 ≤ y₁ i := marginal_nonneg ν _ i
  have hy (i) : y i = y₀ i + y₁ i := by
    change average ν _ = average ν _ + average ν _
    rw [← average_add]
    congr 1
    funext W
    have hm := top_mem G W
    by_cases h : i = top G W
    · subst i; simp [indicator,hm]
    · simp [indicator,h]
  have hmass : ∑ i, y₀ i = 1 := by
    change weight y₀ univ = _
    rw [show y₀ = fun i => average ν (fun W => indicator {top G W} i) from rfl, ← average_weight]
    simp [weight_indicator]
  let X (W : Winners G) : ℝ := weight x (initialSegment (top G W))
  have upper (W : Winners G) : X W ≤ weight (1-x) (W.val.erase (top G W)) := by
    let P := initialSegment (top G W)
    let B := W.val.erase (top G W)
    have hL (L : Losers G) : weight (indicator L.val) P ≤ (B.card : ℝ) - weight (indicator L.val) B := by
      rw [weight_indicator,weight_indicator,inter_comm P,inter_comm B]
      have h := exchange G hc L W
      change (L.val ∩ P).card + (L.val ∩ B).card < W.val.card at h
      have hb : B.card + 1 = W.val.card := by
        dsimp [B]; rw [card_erase_of_mem (top_mem G W)]
        have := (winner_nonempty G W.property).card_pos
        omega
      have hh : (L.val ∩ P).card + (L.val ∩ B).card ≤ B.card := by omega
      have hc' : ((L.val ∩ P).card : ℝ) + ((L.val ∩ B).card : ℝ) ≤ B.card := by exact_mod_cast hh
      linarith
    have hh := average_mono μ hL
    rw [average_sub, average_const, average_weight, average_weight] at hh
    change X W ≤ weight (1-x) B
    rwa [weight_sub, weight_one]
  have hupper : average ν X ≤ dot (1-x) y₁ := by
    rw [dot_marginal]
    exact average_mono ν upper
  let I (W V : Winners G) : ℝ := indicator (initialSegment (top G W)) (top G V)
  have hlower (W : Winners G) : t * average ν (I W) ≤ X W := by
    let P := initialSegment (top G W)
    have hi (V : Winners G) : I W V ≤ weight (indicator V.val) P := by
      by_cases hm : top G V ∈ P
      · have hs := Finset.single_le_sum (f := indicator V.val)
          (fun i _ => indicator_nonneg V.val i) hm
        change indicator P (top G V) ≤ weight (indicator V.val) P
        rwa [show indicator P (top G V) = indicator V.val (top G V) by simp [indicator,hm,top_mem]]
      · change indicator P (top G V) ≤ weight (indicator V.val) P
        simpa only [indicator, hm, if_false] using
          (Finset.sum_nonneg (s := P) (fun i _ => indicator_nonneg V.val i))
    have hh := average_mono ν hi
    rw [average_weight] at hh
    have htw : t * weight y P ≤ X W := by
      change t * (∑ i ∈ P, y i) ≤ ∑ i ∈ P, x i
      rw [Finset.mul_sum]
      exact sum_le_sum (fun i _ => hdual i)
    exact (mul_le_mul_of_nonneg_left hh ht.le).trans htw
  have hhalf : 1/2 ≤ average ν (fun W => average ν (I W)) := by
    have hsym (W V : Winners G) : 1 ≤ I W V + I V W := by
      rcases le_total (top G W) (top G V) with h | h
      · simp [I, indicator, initialSegment, h]; positivity
      · simp [I, indicator, initialSegment, h]; positivity
    have hh := average_mono ν (fun W => average_mono ν (hsym W))
    simp only [average_const, average_add] at hh
    rw [average_flip ν ν (fun W V => I V W)] at hh
    linarith
  have half_le : t/2 ≤ average ν X := by
    have hh := average_mono ν hlower
    rw [average_mul] at hh
    nlinarith [mul_le_mul_of_nonneg_left hhalf ht.le]
  have term (i : Fin n) : t * ((1-x i) * y₁ i) ≤ (1-t*y₀ i)/4 := by
    have hd : t*y₀ i + t*y₁ i ≤ x i := by
      have hh := hdual i
      change t * y i ≤ x i at hh
      rwa [hy, mul_add] at hh
    have ht0 := mul_nonneg ht.le (hy0 i)
    have ht1 := mul_nonneg ht.le (hy1 i)
    have hc : 0 ≤ 1-t*y₀ i := by linarith [hx1 i]
    have hh : t*y₁ i ≤ x i * (1-t*y₀ i) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hx1 i)) ht0]
    have h1 := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (hx1 i))
    have h2 : x i * (1-x i) ≤ 1/4 := by nlinarith [sq_nonneg (x i - 1/2)]
    nlinarith [mul_le_mul_of_nonneg_right h2 hc]
  have hs : t * dot (1-x) y₁ ≤ ((n : ℝ)-t)/4 := by
    simp only [dot, Pi.sub_apply, Pi.one_apply, Finset.mul_sum]
    calc
      _ ≤ ∑ i, (1-t*y₀ i)/4 := sum_le_sum fun i _ => term i
      _ = _ := by simp [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass]
  nlinarith [mul_le_mul_of_nonneg_left (half_le.trans hupper) ht.le]

/-- Theorem 13 of the manuscript. -/
theorem complete_upper (hc : OrderedComplete G) :
    alpha G ≤ (Real.sqrt (8*(n : ℝ)+1)-1)/4 := by
  let b := (Real.sqrt (8*(n : ℝ)+1)-1)/4
  have hroot : (Real.sqrt (8*(n : ℝ)+1))^2 = 8*(n : ℝ)+1 := Real.sq_sqrt (by positivity)
  have hb0 : 0 ≤ b := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 8*(n : ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [Real.sqrt_one] at h
    dsimp [b]; linarith
  have hb : 2*b^2+b = (n : ℝ) := by dsimp [b]; nlinarith
  by_contra! h
  obtain ⟨t,hbt,hta⟩ := exists_between h
  change b < t at hbt
  have ht : 0 < t := hb0.trans_lt hbt
  have hn : ¬ Certificate G t := fun hh => (not_le_of_gt hta) (alpha_le hh)
  obtain ⟨μ,ν,hd⟩ := dual_of_no_certificate G ht hn
  have h := dual_complete_bound G hc ht μ ν hd
  nlinarith [mul_pos (sub_pos.mpr hbt) (show 0 < t+b by linarith)]

private def crossGame (A : Coalition n) (hA : A.Nonempty) (hB : Aᶜ.Nonempty) : Game n where
  Wins S := (S ∩ A).Nonempty ∧ (S ∩ Aᶜ).Nonempty
  monotone := by
    intro S T h hw
    exact ⟨hw.1.mono (inter_subset_inter h (fun _ hx => hx)),
      hw.2.mono (inter_subset_inter h (fun _ hx => hx))⟩
  empty_loses := by simp
  univ_wins := by simpa using And.intro hA hB

private theorem cross_game_lower (A : Coalition n) (hA : A.Nonempty) (hB : Aᶜ.Nonempty) :
    (A.card : ℝ) * (Aᶜ.card : ℝ) / n ≤ alpha (crossGame A hA hB) := by
  apply le_alpha
  rintro u ⟨p, hp, hw, hl⟩
  have hLA : ¬ (crossGame A hA hB).Wins A := by simp [crossGame]
  have hLB : ¬ (crossGame A hA hB).Wins Aᶜ := by simp [crossGame, inter_comm Aᶜ A]
  have hpA := hl A hLA
  have hpB := hl Aᶜ hLB
  have he (i : Fin n) (hi : i ∈ A) (j : Fin n) (hj : j ∈ Aᶜ) : 1 ≤ p i + p j := by
    have hji : j ∉ A := by simpa using hj
    have hij : i ≠ j := fun h => hji (h ▸ hi)
    have hw' := hw {i,j} (show (({i,j} : Coalition n) ∩ A).Nonempty ∧
        (({i,j} : Coalition n) ∩ Aᶜ).Nonempty from
      ⟨⟨i,by simp [hi]⟩,⟨j,mem_inter.mpr ⟨by simp,hj⟩⟩⟩)
    simpa [weight,hij] using hw'
  have hh : (∑ i ∈ A, ∑ j ∈ Aᶜ, (1 : ℝ)) ≤ ∑ i ∈ A, ∑ j ∈ Aᶜ, (p i+p j) :=
    sum_le_sum (fun i hi => sum_le_sum (fun j hj => he i hi j hj))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hh
  have eq : (∑ i ∈ A, (Aᶜ.card : ℝ) * p i) = (Aᶜ.card : ℝ) * weight p A := by
    simp [weight, mul_sum]
  have hcard : (A.card : ℝ) + (Aᶜ.card : ℝ) = n := by
    have ha : A.card ≤ n := by simpa using card_le_univ A
    exact_mod_cast (show A.card + Aᶜ.card = n by rw [card_compl, Fintype.card_fin]; omega)
  have hn : (0 : ℝ) < n := by
    have := hA.card_pos
    have := (show A.card ≤ n by simpa using card_le_univ A)
    exact_mod_cast (show 0 < n by omega)
  apply (div_le_iff₀ hn).mpr
  have h1 := mul_le_mul_of_nonneg_left hpA (Nat.cast_nonneg (α := ℝ) Aᶜ.card)
  have h2 := mul_le_mul_of_nonneg_left hpB (Nat.cast_nonneg (α := ℝ) A.card)
  unfold weight at hpA hpB h1 h2
  dsimp [weight] at eq
  nlinarith [congrArg (fun z : ℝ => z*u) hcard]

def sharpBound (n : ℕ) : ℝ :=
  ((n/2 : ℕ) : ℝ) * ((n-n/2 : ℕ) : ℝ) / (n : ℝ)

theorem sharpBound_eq (n : ℕ) :
    sharpBound n = ((n^2/4 : ℕ) : ℝ) / (n : ℝ) := by
  unfold sharpBound
  have h : (n/2)*(n-n/2) = n^2/4 := by
    have hdiv : 2*(n/2) + n%2 = n := Nat.div_add_mod n 2
    have hmod : n%2 < 2 := Nat.mod_lt _ (by decide)
    let k := n/2
    change k*(n-k) = _
    change 2*k + n%2 = n at hdiv
    have hk : k ≤ n := by omega
    rcases (show n = 2*k ∨ n = 2*k+1 by omega) with he | he
    · have hnum : n^2 = (k*k)*4 := by rw [he]; ring
      rw [hnum, Nat.mul_div_cancel _ (by decide)]; congr 1; omega
    · have hnum : n^2 = 4*(k*(k+1))+1 := by rw [he]; ring
      rw [hnum, Nat.mul_add_div (by decide : 0 < 4)]
      simp only [Nat.reduceDiv, Nat.add_zero]; congr 1; omega
  exact congrArg (fun z : ℝ => z / (n : ℝ)) (by exact_mod_cast h :
    ((n/2 : ℕ) : ℝ) * ((n-n/2 : ℕ) : ℝ) = ((n^2/4 : ℕ) : ℝ))

/-- Theorem 1 (upper bound), expressed using the integer floor. -/
theorem universal_upper (G : Game n) : alpha G ≤ ((n^2/4 : ℕ) : ℝ) / n := by
  classical
  rw [← sharpBound_eq]
  have hn0 : n ≠ 0 := by
    intro h; subst n
    exact G.empty_loses (by simpa using G.univ_wins)
  by_cases hn1 : n = 1
  · subst n
    apply alpha_le
    refine ⟨fun _ => 1,fun _ => zero_le_one, ?_, ?_⟩
    · intro W hW
      simpa [weight] using (show (1 : ℝ) ≤ W.card by exact_mod_cast (winner_nonempty G hW).card_pos)
    · intro L hL
      have h : L = ∅ := by
        by_contra! h
        have h1 : L.card = 1 := by
          have := card_pos.mpr h
          have hle : L.card ≤ 1 := by simpa using card_le_univ L
          omega
        have hu : L = univ := eq_of_subset_of_card_le (subset_univ L) (by simp [h1])
        exact hL (hu ▸ G.univ_wins)
      simp [h,weight,sharpBound]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨k,hk⟩ := h
    have hn' : (n : ℝ) = 2*k := by exact_mod_cast (show n = 2*k by omega)
    have he : sharpBound n = (n : ℝ)/4 := by
      unfold sharpBound
      rw [show n/2 = k by omega,show n-k = k by omega]
      field_simp
      nlinarith
    rw [he]
    exact alpha_le (projection_upper G).1
  · have ho := h
    obtain ⟨k,hk⟩ := h
    have hn' : (n : ℝ) = 2*k+1 := by exact_mod_cast (show n = 2*k+1 by omega)
    have he : sharpBound n = (n : ℝ)/4 - 1/(4*(n : ℝ)) := by
      unfold sharpBound
      rw [show n/2 = k by omega,show n-k = k+1 by omega,Nat.cast_add,Nat.cast_one]
      field_simp
      nlinarith
    rw [he]
    exact alpha_le ((projection_upper G).2 ho (by omega))

/-- A balanced complete bipartite graph attains the universal bound. -/
theorem universal_attainment (hn : 2 ≤ n) :
    ∃ G : Game n, alpha G = ((n^2/4 : ℕ) : ℝ) / n := by
  classical
  let A : Coalition n := univ.map (Fin.castLEEmb (show n/2 ≤ n by omega))
  have hcard : A.card = n/2 := by simp [A]
  have hcomp : Aᶜ.card = n-n/2 := by simp [card_compl,hcard]
  have hA : A.Nonempty := card_pos.mp (by omega)
  have hB : Aᶜ.Nonempty := card_pos.mp (by omega)
  refine ⟨crossGame A hA hB, le_antisymm (universal_upper _) ?_⟩
  rw [← sharpBound_eq, sharpBound]
  simpa only [hcard,hcomp] using cross_game_lower A hA hB

private def below (n c : ℕ) : Coalition n := univ.filter (fun i : Fin n => i.val < c)

private theorem mem_below {c : ℕ} {i : Fin n} : i ∈ below n c ↔ i.val < c := by
  simp [below]

private theorem below_card {c : ℕ} (hc : c ≤ n) : (below n c).card = c := by
  have he : below n c = univ.map (Fin.castLEEmb hc) := by
    ext i
    rw [mem_below, mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩,mem_univ _,Fin.ext rfl⟩
    · rintro ⟨j,_,rfl⟩
      exact j.isLt
  simp [he]

/-! The full two-type construction of Proposition 12. -/

private theorem containing_subsets_card (B : Coalition n) (i : Fin n) (hi : i ∈ B)
    (b : ℕ) (hb : 0 < b) :
    ((powersetCard b B).filter (fun S => i ∈ S)).card = (B.card-1).choose (b-1) := by
  classical
  rw [← card_erase_of_mem hi, ← card_powersetCard]
  refine card_bij (fun S _ => S.erase i) ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS,hiS⟩ := mem_filter.mp hS
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
    apply mem_powersetCard.mpr
    refine ⟨?_, by rw [card_erase_of_mem hiS,hcard]⟩
    intro j hj
    exact mem_erase.mpr ⟨(mem_erase.mp hj).1,hsub (mem_erase.mp hj).2⟩
  · intro S hS T hT he
    change S.erase i = T.erase i at he
    rw [← insert_erase (mem_filter.mp hS).2, ← insert_erase (mem_filter.mp hT).2, he]
  · intro S hS
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
    have hn : i ∉ S := fun h => (mem_erase.mp (hsub h)).1 rfl
    refine ⟨insert i S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,by simp⟩,?_⟩
    · exact insert_subset hi (fun j hj => mem_of_mem_erase (hsub hj))
    · rw [card_insert_of_notMem hn,hcard]
      omega
    · simp [hn]

private theorem sum_fixed_card_weights (B : Coalition n) (p : Weights n)
    (b : ℕ) (hb : 0 < b) :
    (∑ S ∈ powersetCard b B, weight p S) = ((B.card-1).choose (b-1) : ℕ) * weight p B := by
  classical
  let P := powersetCard b B
  calc
    _ = ∑ S ∈ P, ∑ i ∈ B, if i ∈ S then p i else 0 := by
      apply sum_congr rfl
      intro S hS
      have hsub := (mem_powersetCard.mp hS).1
      have hfilter : B.filter (fun i => i ∈ S) = S := by
        ext i
        simp only [mem_filter]
        exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
      rw [← sum_filter,hfilter]
      rfl
    _ = _ := by
      rw [sum_comm]
      simp only [weight, Finset.mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter, sum_const, nsmul_eq_mul, containing_subsets_card B i hi b hb]

/-- All n players participate. A winner meets the first b players and has
at least b+1 members. -/
def manuscriptTwoType (b : ℕ) (hb : 0 < b) (hN : 2*b ≤ n) : Game n where
  Wins S := (S ∩ below n b).Nonempty ∧ b < S.card
  monotone := by
    intro S T h hS
    exact ⟨hS.1.mono (inter_subset_inter h (fun _ hi => hi)), hS.2.trans_le (card_mono h)⟩
  empty_loses := by simp
  univ_wins := by
    have h1 : b ≤ n := by omega
    have h2 : b < n := by omega
    simpa [← card_pos,below_card h1] using And.intro hb h2

theorem manuscript_two_type_complete (b : ℕ) (hb : 0 < b) (hN : 2*b ≤ n) :
    OrderedComplete (manuscriptTwoType b hb hN) := by
  intro S i j hij hi hj h
  refine ⟨?_,?_⟩
  · obtain ⟨k,hk⟩ := h.1
    rcases mem_insert.mp (mem_inter.mp hk).1 with rfl | hS
    · exact ⟨i,mem_inter.mpr ⟨mem_insert_self _ _,
        mem_below.mpr (lt_of_le_of_lt hij (mem_below.mp (mem_inter.mp hk).2))⟩⟩
    · exact ⟨k,mem_inter.mpr ⟨mem_insert_of_mem hS,(mem_inter.mp hk).2⟩⟩
  · have hh := h.2
    change b < (insert j S).card at hh
    change b < (insert i S).card
    simpa [card_insert_of_notMem hi,card_insert_of_notMem hj] using hh

/-- Proposition 12 for its full range, with every weak player active. -/
theorem manuscript_two_type_lower (b : ℕ) (hb : 0 < b) (hN : 2*b ≤ n) :
    (b : ℝ)/(1+(b : ℝ)^2/((n-b : ℕ) : ℝ)) ≤ alpha (manuscriptTwoType b hb hN) := by
  classical
  apply le_alpha
  rintro u ⟨p,hp,hw,hl⟩
  let A : Coalition n := below n b
  let B : Coalition n := Aᶜ
  have hA : A.card = b := below_card (by omega)
  have hB : B.card = n-b := by simp [B,card_compl,hA]
  have hB' : b ≤ B.card := by omega
  have huA : weight p A ≤ u := hl A (fun h => by have hh := h.2; change b < A.card at hh; omega)
  have huB : weight p B ≤ u := hl B (fun h => by
    obtain ⟨i,hi⟩ := h.1
    exact (mem_compl.mp (mem_inter.mp hi).1) (mem_inter.mp hi).2)
  let P := powersetCard b B
  let C : ℝ := P.card
  let K : ℝ := ((B.card-1).choose (b-1) : ℕ)
  have hC : 0 < C := by
    change (0 : ℝ) < (P.card : ℝ)
    exact_mod_cast ((powersetCard_nonempty.mpr hB').card_pos)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hBR : (0 : ℝ) < B.card := by exact_mod_cast (show 0 < B.card by omega)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKC : K * (B.card : ℝ) = C * (b : ℝ) := calc
    _ = ∑ S ∈ P, weight 1 S := by
      simpa only [weight_one] using (sum_fixed_card_weights B (1 : Weights n) b hb).symm
    _ = _ := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl (fun S hS => by rw [weight_one,(mem_powersetCard.mp hS).2])
  have win (i : Fin n) (hi : i ∈ A) (S : Coalition n) (hS : S ∈ P) :
      1 ≤ p i + weight p S := by
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
    have hnot : i ∉ S := fun h => (mem_compl.mp (hsub h)) hi
    have hwin : (manuscriptTwoType b hb hN).Wins (insert i S) := by
      refine ⟨⟨i,mem_inter.mpr ⟨mem_insert_self _ _,hi⟩⟩,?_⟩
      change b < (insert i S).card
      rw [card_insert_of_notMem hnot,hcard]
      omega
    simpa [weight, sum_insert hnot] using hw _ hwin
  have hsum : C*(b : ℝ) ≤ C*weight p A + (b : ℝ)*K*weight p B := by
    have htotal : (∑ i ∈ A, ∑ _S ∈ P, (1 : ℝ)) ≤
        ∑ i ∈ A, ∑ S ∈ P, (p i + weight p S) :=
      sum_le_sum fun i hi => sum_le_sum fun S hS => win i hi S hS
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hA, mul_one, ← Finset.mul_sum] at htotal
    change (b : ℝ)*C ≤ C*weight p A + (b : ℝ)*(∑ S ∈ powersetCard b B, weight p S) at htotal
    rw [sum_fixed_card_weights B p b hb] at htotal
    linarith
  have hup : C*(b : ℝ) ≤ C*u + (b : ℝ)*K*u := by
    linarith [mul_le_mul_of_nonneg_left huA hC.le,
      mul_le_mul_of_nonneg_left huB (mul_nonneg hbR.le hK)]
  have hscaled := mul_le_mul_of_nonneg_left hup hBR.le
  have hcancel : C*((b : ℝ)*B.card) ≤ C*(u*B.card+(b : ℝ)^2*u) := by
    calc
      _ = (B.card : ℝ)*(C*b) := by ring
      _ ≤ (B.card : ℝ)*(C*u+(b : ℝ)*K*u) := hscaled
      _ = C*(u*B.card+(b : ℝ)^2*u) := by
        linear_combination ((b : ℝ)*u)*hKC
  have hfinal := le_of_mul_le_mul_left hcancel hC
  have hpos : 0 < 1+(b : ℝ)^2/(B.card : ℝ) := by positivity
  rw [← hB, div_le_iff₀ hpos]
  apply le_of_mul_le_mul_right _ hBR
  calc
    _ = (b : ℝ)*B.card := rfl
    _ ≤ u*B.card+(b : ℝ)^2*u := hfinal
    _ = _ := by field_simp

/-- The dual lower bound in Proposition 12 is attained by two constant weights. -/
theorem manuscript_two_type_value (b : ℕ) (hb : 0 < b) (hN : 2*b ≤ n) :
    alpha (manuscriptTwoType b hb hN) = (b : ℝ)/(1+(b : ℝ)^2/((n-b : ℕ) : ℝ)) := by
  refine le_antisymm (alpha_le ?_) (manuscript_two_type_lower b hb hN)
  let A : Coalition n := below n b
  let B : Coalition n := Aᶜ
  let m : ℝ := (n-b : ℕ)
  let t : ℝ := (b : ℝ)/(1+(b : ℝ)^2/m)
  let s := t/b
  let w := t/m
  have hmNat : b ≤ n-b := by omega
  have hm : (b : ℝ) ≤ m := by
    change (b : ℝ) ≤ ((n-b : ℕ) : ℝ)
    exact_mod_cast hmNat
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hmR := hbR.trans_le hm
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hs : 0 ≤ s := div_nonneg ht hbR.le
  have hw : 0 ≤ w := div_nonneg ht hmR.le
  have hws : w ≤ s := div_le_div_of_nonneg_left ht hbR hm
  have hone : s+(b : ℝ)*w = 1 := by
    have hh : t*(1+(b : ℝ)^2/m) = b := by
      dsimp [t]
      exact div_mul_cancel₀ _ (by positivity)
    dsimp [s,w]
    field_simp [hbR.ne',hmR.ne'] at hh ⊢
    nlinarith
  let p : Weights n := fun i => if i ∈ A then s else w
  have hp (i) : 0 ≤ p i := by dsimp [p]; split <;> assumption
  have hlo (i) : w ≤ p i := by dsimp [p]; split <;> linarith
  have hhi (i) : p i ≤ s := by dsimp [p]; split <;> linarith
  refine ⟨p,hp,?_ ,?_⟩
  · intro S hS
    have hcard := hS.2
    obtain ⟨i,hi⟩ := hS.1
    have hiS := (mem_inter.mp hi).1
    have hiA : i ∈ A := (mem_inter.mp hi).2
    have hrest : (b : ℝ) ≤ (S.erase i).card := by
      exact_mod_cast (show b ≤ (S.erase i).card by rw [card_erase_of_mem hiS]; omega)
    have hsum : ((S.erase i).card : ℝ)*w ≤ ∑ j ∈ S.erase i, p j := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s := S.erase i) (fun j _ => hlo j))
    have hsplit : weight p S = p i + ∑ j ∈ S.erase i, p j := by
      unfold weight
      conv_lhs => rw [← insert_erase hiS]
      rw [sum_insert (by simp)]
    rw [hsplit,show p i = s by simp [p,hiA]]
    linarith [mul_le_mul_of_nonneg_right hrest hw]
  · intro S hS
    by_cases hi : (S ∩ A).Nonempty
    · have hcard : (S.card : ℝ) ≤ b := by
        exact_mod_cast (show S.card ≤ b from le_of_not_gt (fun h => hS ⟨hi,h⟩))
      have hsum : weight p S ≤ (S.card : ℝ)*s := by
        simpa only [weight,sum_const,nsmul_eq_mul] using (sum_le_sum (s := S) (fun i _ => hhi i))
      have he : (b : ℝ)*s = t := by dsimp [s]; field_simp
      linarith [mul_le_mul_of_nonneg_right hcard hs]
    · have hsub : S ⊆ B := by
        intro i hiS
        exact mem_compl.mpr fun hiA => hi ⟨i,mem_inter.mpr ⟨hiS,hiA⟩⟩
      have hcard : (B.card : ℝ) = m := by
        simp [B,A,m,card_compl,below_card (show b ≤ n by omega)]
      have hsum : weight p S = (S.card : ℝ)*w := by
        unfold weight
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun i hiS => by simp [p,(mem_compl.mp (hsub hiS))]
      have hle : (S.card : ℝ) ≤ m := by rw [← hcard]; exact_mod_cast card_mono hsub
      have he : m*w = t := by dsimp [w]; field_simp
      linarith [mul_le_mul_of_nonneg_right hle hw]

/-- The finite estimate in Corollary 13 for all n ≥ 4. -/
theorem complete_lower (hn : 4 ≤ n) :
    ∃ G : Game n, OrderedComplete G ∧ Real.sqrt (n : ℝ)/2 - 1 ≤ alpha G := by
  let k := Nat.sqrt n
  let b := k-1
  have hk2 : 2 ≤ k := Nat.le_sqrt.mpr (by simpa using hn)
  have hb : 0 < b := by dsimp [b]; omega
  have hb1 : b+1 = k := by dsimp [b]; omega
  have hN : b+b*b ≤ n := by
    calc
      b+b*b = (b+1)*b := by ring
      _ ≤ k*k := by rw [hb1]; gcongr; omega
      _ ≤ n := Nat.sqrt_le n
  have h2b : 2*b ≤ n := by
    have he := Nat.mul_le_mul_right b (show 1 ≤ b by omega)
    simp only [one_mul] at he
    omega
  have hR : (b : ℝ)^2 ≤ ((n-b : ℕ) : ℝ) := by
    exact_mod_cast (show b^2 ≤ n-b by rw [pow_two]; omega)
  have hm : (0 : ℝ) < ((n-b : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-b by omega)
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hhalf : (b : ℝ)/2 ≤ alpha (manuscriptTwoType b hb h2b) := by
    apply le_trans _ (manuscript_two_type_lower b hb h2b)
    have hd : 1+(b : ℝ)^2/((n-b : ℕ) : ℝ) ≤ 2 := by
      have := (div_le_one hm).mpr hR
      linarith
    exact div_le_div_of_nonneg_left hbR (by positivity) hd
  refine ⟨manuscriptTwoType b hb h2b, manuscript_two_type_complete b hb h2b, le_trans ?_ hhalf⟩
  have hl : (n : ℝ) ≤ ((k : ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have hs := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_sq (by positivity)] at hs
  have hbk : (b : ℝ)+1 = k := by exact_mod_cast hb1
  linarith

/-- The simpler strict upper bound stated alongside the quadratic bound. -/
theorem complete_strict (hc : OrderedComplete G) : alpha G < Real.sqrt ((n : ℝ)/2) := by
  have h := complete_upper G hc
  have hn : 0 < n := by
    by_contra! hn
    have he : n = 0 := by omega
    subst n
    exact G.empty_loses (by simpa using G.univ_wins)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (Real.sqrt ((n : ℝ)/2))^2 = (n : ℝ)/2 := Real.sq_sqrt (by positivity)
  have hs : (Real.sqrt (8*(n : ℝ)+1))^2 = 8*(n : ℝ)+1 := Real.sq_sqrt (by positivity)
  have hp : 0 < Real.sqrt ((n : ℝ)/2) := Real.sqrt_pos.2 (by positivity)
  have hh : Real.sqrt (8*(n : ℝ)+1) < 4*Real.sqrt ((n : ℝ)/2)+1 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith
  linarith

theorem minimum_norm_certificate :
    ∃ p : Weights n, (∀ i, 0 ≤ p i) ∧ (∀ W, G.Wins W → 1 ≤ weight p W) ∧
      (∀ q : Weights n, (∀ W, G.Wins W → 1 ≤ weight q W) → sq p ≤ sq q) ∧
      (∀ L, ¬ G.Wins L → weight p L ≤ (n : ℝ)/4) ∧
      (Odd n → 3 ≤ n → ∀ L, ¬G.Wins L → weight p L ≤ (n : ℝ)/4 - 1/(4*(n : ℝ))) := by
  classical
  obtain ⟨p, m, hp, hw, hm, ht, he, hs⟩ := projection_weights G
  have hL := losing_bound_for_projection G hm ht he hs
  refine ⟨p,hp,fun W hW => hw ⟨W,hW⟩,?_,fun L h => (hL L h).1,
    fun ho hn L h => (hL L h).2 ho hn⟩
  intro q hq
  have eq : dot q p = ∑ W, m W * weight q W.val := by
    simp only [dot, he, mul_sum, sum_comm (s := (univ : Coalition n))]
    apply sum_congr rfl
    intro W _
    rw [← dot_indicator, dot, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hlo : sq p ≤ dot q p := by
    rw [hs,eq]
    exact sum_le_sum fun W _ => by simpa using mul_le_mul_of_nonneg_left (hq W.val W.property) (hm W)
  have h2 : sq (q-p) = sq q + sq p - 2*dot q p := by
    simp only [sq,dot,Pi.sub_apply,Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  have hn : 0 ≤ sq (q-p) := by rw [sq_eq_sum]; exact sum_nonneg fun _ _ => sq_nonneg _
  linarith

def Game.relabel (G : Game n) (e : Equiv.Perm (Fin n)) : Game n where
  Wins S := G.Wins (S.map e.toEmbedding)
  monotone := by
    intro S T h hw
    exact G.monotone (Finset.map_subset_map.mpr h) hw
  empty_loses := by simpa using G.empty_loses
  univ_wins := by simpa only [Finset.map_univ_equiv] using G.univ_wins

/-- Relabeling only permutes the weights, so the threshold is unchanged. -/
theorem alpha_relabel (e : Equiv.Perm (Fin n)) : alpha (G.relabel e) = alpha G := by
  have hmap (S : Coalition n) : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
    ext i
    simp
  have h : ∀ t, Certificate (G.relabel e) t ↔ Certificate G t := by
    intro t
    constructor
    · rintro ⟨p,hp,hw,hl⟩
      refine ⟨p ∘ e.symm,fun i => hp _,fun W hW => ?_,fun L hL => ?_⟩
      · simpa only [weight, Finset.sum_map, Equiv.toEmbedding_apply, Function.comp_apply] using
          hw (W.map e.symm.toEmbedding) (by simpa only [Game.relabel,hmap] using hW)
      · simpa only [weight, Finset.sum_map, Equiv.toEmbedding_apply, Function.comp_apply] using
          hl (L.map e.symm.toEmbedding) (by simpa only [Game.relabel,hmap] using hL)
    · rintro ⟨p,hp,hw,hl⟩
      refine ⟨p ∘ e,fun i => hp _,fun W hW => ?_,fun L hL => ?_⟩
      · simpa only [weight, Finset.sum_map, Equiv.toEmbedding_apply, Function.comp_apply] using hw _ hW
      · simpa only [weight, Finset.sum_map, Equiv.toEmbedding_apply, Function.comp_apply] using hl _ hL
  unfold alpha
  congr 1
  exact Set.ext h

/-- The complete-game bound in an arbitrary numbering. -/
theorem complete_upper_relabelled
    (hc : ∃ e : Equiv.Perm (Fin n), OrderedComplete (G.relabel e)) :
    alpha G ≤ (Real.sqrt (8*(n : ℝ)+1)-1)/4 := by
  obtain ⟨e,he⟩ := hc
  rw [← alpha_relabel G e]
  exact complete_upper _ he

-- The kernel reports the axioms of the checked endpoints.
#print axioms universal_upper
#print axioms universal_attainment
#print axioms minimum_norm_certificate
#print axioms complete_upper
#print axioms complete_upper_relabelled
#print axioms complete_strict
#print axioms manuscript_two_type_complete
#print axioms manuscript_two_type_lower
#print axioms manuscript_two_type_value
#print axioms complete_lower

end
end FreixasKurz

import Init

/-!
  A GCD recurrence and a verified reduction of the twin prime problem.
  Lean 4.22.0 with Init. From the directory containing this file, run
      lean TwinReduction.lean

  Indexing starts at zero. The clock reads n + 1 + j before step j.
  After the fuel reaches zero we append ones, leaving the LCM unchanged.

  This file derives the conclusion from finite inequalities on arbitrarily
  large intervals. Those inequalities remain hypotheses of the theorem.
  The analytic sieve arguments are outside this formalization.
-/

namespace TwinReduction

def takeStep (t a : Nat) : Nat :=
  if a = 0 then 1 else Nat.gcd a (t * t - 1)

def fuel (n : Nat) : Nat → Nat
  | 0 => n * n - 1
  | j + 1 =>
    fuel n j - takeStep (n + 1 + j) (fuel n j)

def jump (n j : Nat) : Nat := takeStep (n + 1 + j) (fuel n j)

theorem advance (n j : Nat) :
    fuel n (j+1) = fuel n j - jump n j := by
  rfl

theorem jump_positive (n j : Nat) : 0 < jump n j := by
  unfold jump takeStep
  split
  · exact Nat.zero_lt_one
  · exact Nat.gcd_pos_of_pos_left _ (by omega)

theorem jump_fits (n j : Nat) (h : 0 < fuel n j) :
    jump n j ≤ fuel n j := by
  unfold jump takeStep
  rw [if_neg (by omega)]
  exact Nat.le_of_dvd h (Nat.gcd_dvd_left _ _)

theorem fuel_upper (n j : Nat) : fuel n j ≤ n * n - 1 - j := by
  induction j with
  | zero => simp [fuel]
  | succ j ih =>
    rw [advance]
    have := jump_positive n j
    omega

theorem ends (n : Nat) : fuel n (n*n-1) = 0 := by
  have := fuel_upper n (n*n-1)
  omega

def prefixLCM (n : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => Nat.lcm (prefixLCM n j) (jump n j)

def fullLCM (n : Nat) : Nat := prefixLCM n (n*n)

theorem lcm_positive (n j : Nat) : 0 < prefixLCM n j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih => exact Nat.lcm_pos ih (jump_positive n j)

theorem jump_divides {n j b : Nat} (h : j < b) :
    jump n j ∣ prefixLCM n b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [prefixLCM]
    by_cases hj : j = b
    · subst j
      exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem bounded_jump {n X : Nat} (hm : fullLCM n ≤ X) (j : Nat) :
    jump n j ≤ X := by
  have hp := lcm_positive n (n*n)
  unfold fullLCM at hm
  by_cases hj : j < n*n
  · exact Nat.le_trans (Nat.le_of_dvd hp (jump_divides hj)) hm
  · have hh := fuel_upper n j
    have hz : fuel n j = 0 := by omega
    simp [jump, takeStep, hz]
    omega

theorem fuel_lower {n X : Nat} (hm : fullLCM n ≤ X) (j : Nat) :
    n*n-1 ≤ fuel n j + j*X := by
  induction j with
  | zero => simp [fuel]
  | succ j ih =>
    rw [advance, Nat.succ_mul]
    have := bounded_jump hm j
    omega

/-- Elementary definition of primality using all natural divisors. -/
def IsPrime (v : Nat) : Prop :=
  2 ≤ v ∧ ∀ d : Nat, d ∣ v → d = 1 ∨ d = v

theorem small_divisor_test {n v : Nat}
    (h2 : 2 ≤ v) (hs : v < (n+1)*(n+1))
    (hf : ∀ d : Nat, 1 < d → d ≤ n → ¬ d ∣ v) :
    IsPrime v := by
  refine ⟨h2, ?_⟩
  intro d hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  right
  obtain ⟨k, hk⟩ := hd
  by_cases hk1 : k = 1
  · rw [hk, hk1, Nat.mul_one]
  have hdz : d ≠ 0 := by
    intro he
    rw [he, Nat.zero_mul] at hk
    omega
  have hkz : k ≠ 0 := by
    intro he
    rw [he, Nat.mul_zero] at hk
    omega
  have hdn : n + 1 ≤ d := by
    by_cases h : d ≤ n
    · exact False.elim (hf d (by omega) h ⟨k, hk⟩)
    · omega
  have hkn : n + 1 ≤ k := by
    by_cases h : k ≤ n
    · exact False.elim (hf k (by omega) h ⟨d, by rw [hk, Nat.mul_comm]⟩)
    · omega
  have := Nat.mul_le_mul hdn hkn
  omega

theorem one_tail (n j : Nat) (u : ∀ i, j ≤ i → jump n i = 1) (r : Nat) :
    fuel n (j+r) = fuel n j - r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, advance, ih, u _ (by omega)]
    omega

theorem no_small_factor {n j : Nat}
    (u : ∀ i, j ≤ i → jump n i = 1)
    (hf : n ≤ fuel n j) (d : Nat) (hd : 1 < d) (hu : d ≤ n) :
    ¬ d ∣ (n + 1 + j + fuel n j - 1) ∧
    ¬ d ∣ (n + 1 + j + fuel n j + 1) := by
  let r := fuel n j - d
  let t := n + 1 + (j + r)
  have he : fuel n (j+r) = d := by
    rw [one_tail n j u r]
    dsimp [r]
    omega
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hg : Nat.gcd d (t*t-1) = 1 := by
    have e := u (j+r) (by omega)
    unfold jump takeStep at e
    rw [he, if_neg (by omega)] at e
    exact e
  have hbad : ¬ d ∣ (t-1)*(t+1) := by
    intro h
    have e : (t-1)*(t+1) = t*t-1 := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    rw [e] at h
    have dv : d ∣ Nat.gcd d (t*t-1) := Nat.dvd_gcd (Nat.dvd_refl d) h
    rw [hg] at dv
    have := Nat.dvd_one.mp dv
    omega
  constructor
  · intro h
    apply hbad
    apply Nat.dvd_mul_right_of_dvd
    have dv := Nat.dvd_sub h (Nat.dvd_refl d)
    have e : n+1+j+fuel n j-1-d = t-1 := by dsimp [t, r]; omega
    rwa [e] at dv
  · intro h
    apply hbad
    apply Nat.dvd_mul_left_of_dvd
    have dv := Nat.dvd_sub h (Nat.dvd_refl d)
    have e : n+1+j+fuel n j+1-d = t+1 := by dsimp [t, r]; omega
    rwa [e] at dv

theorem prime_pair_of_tail {n j : Nat} (hn : 2 ≤ n)
    (u : ∀ i, j ≤ i → jump n i = 1) (hf : n ≤ fuel n j) :
    ∃ p : Nat, n < p ∧ IsPrime p ∧ IsPrime (p+2) := by
  let p := n+1+j+fuel n j-1
  have hlow : n < p := by dsimp [p]; omega
  have htop : p+2 < (n+1)*(n+1) := by
    have h := fuel_upper n j
    dsimp [p]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨p, hlow, small_divisor_test (n := n) (by omega) (by omega) ?_,
          small_divisor_test (n := n) (by omega) htop ?_⟩
  · intro d hd hu
    exact (no_small_factor u hf d hd hu).1
  · intro d hd hu
    have h : p+2 = n+1+j+fuel n j+1 := by dsimp [p]; omega
    rw [h]
    exact (no_small_factor u hf d hd hu).2

/-- Flag indicating a nonunit subtraction at some step X² ≤ j < b. -/
def late (n X : Nat) : Nat → Bool
  | 0 => false
  | j+1 => late n X j || decide (X*X ≤ j ∧ 1 < jump n j)

theorem late_of_jump {n X j b : Nat} (hx : X*X ≤ j) (hj : j < b)
    (hd : 1 < jump n j) : late n X b = true := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [late, Bool.or_eq_true]
    by_cases h : j = b
    · subst j
      exact Or.inr (decide_eq_true ⟨hx, hd⟩)
    · exact Or.inl (ih (by omega))

theorem unit_after_cut {n X : Nat} (h : late n X (n*n) = false) :
    ∀ j, X*X ≤ j → jump n j = 1 := by
  intro j hj
  by_cases hc : j < n*n
  · have hp := jump_positive n j
    by_cases hh : 1 < jump n j
    · have hnot := late_of_jump hj hc hh
      rw [h] at hnot
      contradiction
    · omega
  · have hq := fuel_upper n j
    have hzero : fuel n j = 0 := by omega
    simp [jump, takeStep, hzero]

theorem pair_from_one_input {N n X : Nat} (hN : 2 ≤ N)
    (hlo : N < n) (hhi : n ≤ N+N)
    (scale : X*X*X + (N+N) + 1 ≤ N*N)
    (hm : fullLCM n ≤ X) (hl : late n X (n*n) = false) :
    ∃ p : Nat, N < p ∧ IsPrime p ∧ IsPrime (p+2) := by
  have hn : N ≤ n := by omega
  have hsq := Nat.mul_le_mul hn hn
  have hlower := fuel_lower hm (X*X)
  have hf : n ≤ fuel n (X*X) := by omega
  obtain ⟨p,hp,h1,h2⟩ := prime_pair_of_tail (Nat.le_trans hN hn) (unit_after_cut hl) hf
  exact ⟨p, by omega, h1, h2⟩

/-- Count the selected inputs among N+1, ..., N+b. -/
def tally (P : Nat → Bool) (N : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => tally P N j + (if P (N+j+1) then 1 else 0)

theorem tally_witness {P Q : Nat → Bool} {N b : Nat}
    (h : tally Q N b < tally P N b) :
    ∃ n : Nat, N < n ∧ n ≤ N+b ∧ P n = true ∧ Q n = false := by
  induction b with
  | zero => simp [tally] at h
  | succ b ih =>
    by_cases hc : tally Q N b < tally P N b
    · obtain ⟨n,h1,h2,h3,h4⟩ := ih hc
      exact ⟨n,h1,by omega,h3,h4⟩
    · refine ⟨N+b+1, by omega, by omega, ?_⟩
      rw [tally, tally] at h
      cases hp : P (N+b+1) <;> cases hq : Q (N+b+1) <;>
        simp [hp,hq] at h ⊢ <;> omega

def small (X n : Nat) : Bool := decide (fullLCM n ≤ X)
def countedLate (X n : Nat) : Bool := small X n && late n X (n*n)
def allCount (N X : Nat) : Nat := tally (small X) N N
def lateCount (N X : Nat) : Nat := tally (countedLate X) N N

theorem pair_from_finite_gap {N X : Nat} (hN : 2 ≤ N)
    (scale : X*X*X + (N+N) + 1 ≤ N*N)
    (gap : lateCount N X < allCount N X) :
    ∃ p : Nat, N < p ∧ IsPrime p ∧ IsPrime (p+2) := by
  unfold lateCount allCount at gap
  obtain ⟨n,lo,hi,yes,no⟩ := tally_witness gap
  have hm : fullLCM n ≤ X := of_decide_eq_true yes
  unfold countedLate at no
  rw [yes, Bool.true_and] at no
  exact pair_from_one_input hN lo hi scale hm no

/-- The missing integer statement. It contains no primality predicate. -/
def UnboundedGap : Prop :=
  ∀ b : Nat, ∃ N X : Nat, b ≤ N ∧ 2 ≤ N ∧
    X*X*X + (N+N) + 1 ≤ N*N ∧ lateCount N X < allCount N X

def InfinitelyManyTwins : Prop :=
  ∀ b : Nat, ∃ p : Nat, b < p ∧ IsPrime p ∧ IsPrime (p+2)

theorem twins_of_gap (h : UnboundedGap) : InfinitelyManyTwins := by
  intro b
  obtain ⟨N,X,hb,hn,hs,hg⟩ := h b
  obtain ⟨p,hp,h1,h2⟩ := pair_from_finite_gap hn hs hg
  exact ⟨p, by omega, h1, h2⟩

/-- Any common separating scale q suffices to compare the two numbers. -/
theorem twins_of_bounds
    (h : ∀ b : Nat, ∃ N X q : Nat, b ≤ N ∧ 2 ≤ N ∧
      X*X*X + (N+N) + 1 ≤ N*N ∧
      lateCount N X * q < N ∧ N ≤ allCount N X * q) :
    InfinitelyManyTwins := by
  apply twins_of_gap
  intro b
  obtain ⟨N,X,q,hb,hn,hs,hu,hl⟩ := h b
  refine ⟨N,X,hb,hn,hs,?_⟩
  by_cases hle : allCount N X ≤ lateCount N X
  · have := Nat.mul_le_mul_right q hle
    omega
  · omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
/-- A small comparison example checked by the Lean kernel. -/
theorem finite_example : allCount 9 3 = 4 ∧ lateCount 9 3 = 0 := by
  decide +kernel

#print axioms finite_example
#print axioms prime_pair_of_tail
#print axioms pair_from_finite_gap
#print axioms twins_of_gap
#print axioms twins_of_bounds
end TwinReduction

/-!
  A finite window criterion. The algebraic conditions below require about
  n/2 checks. They impose no assumption on the full LCM.
-/
namespace TwinReduction

def centre (n j : Nat) : Nat := n + 1 + j + fuel n j

theorem bounded_prefix_fuel {n j X : Nat} (hm : prefixLCM n j ≤ X)
    (i : Nat) (hi : i ≤ j) :
    n*n-1 ≤ fuel n i + i*X := by
  induction i with
  | zero => simp [fuel]
  | succ i ih =>
    have h := ih (by omega)
    have hd := Nat.le_trans (Nat.le_of_dvd (lcm_positive n j) (jump_divides (show i < j from hi))) hm
    rw [advance, Nat.succ_mul]
    omega

private theorem odd_square_sub {x : Nat} (hp : 1 ≤ x) (h : x%2 = 0) :
    (x*x-1)%2 = 1 := by
  have e : (x*x)%2 = 0 := by rw [Nat.mul_mod, h]
  have he : 1*1 ≤ x*x := Nat.mul_le_mul hp hp
  omega

private theorem sq_parity (x : Nat) : (x*x)%2 = x%2 := by
  rw [Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> decide

private theorem parity_of_step {n j : Nat}
    (hi : 0 < fuel n j) (he : centre n j % 2 = 0) :
    jump n j % 2 = 1 := by
  unfold centre at he
  unfold jump takeStep
  rw [if_neg (by omega)]
  let a := fuel n j
  let t := n+1+j
  change Nat.gcd a (t*t-1) % 2 = 1
  change (t+a)%2 = 0 at he
  by_cases h : Nat.gcd a (t*t-1) % 2 = 0
  · have hd : 2 ∣ Nat.gcd a (t*t-1) := Nat.dvd_iff_mod_eq_zero.mpr h
    have hu := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.gcd_dvd_left _ _))
    have hv := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.gcd_dvd_right _ _))
    have ht : 1 ≤ t := by dsimp [t]; omega
    have := odd_square_sub ht (by omega)
    omega
  · omega

theorem centre_even {n j : Nat} (hp : 0 < fuel n j) :
    centre n j % 2 = 0 := by
  induction j with
  | zero =>
    simp [centre, fuel] at *
    have := sq_parity n
    omega
  | succ j ih =>
    rw [advance] at hp
    have he := ih (by omega)
    have ho := parity_of_step (by omega : 0 < fuel n j) he
    unfold centre at *
    rw [advance]
    omega

private theorem mod_left_multiple {d a : Nat} (ha : d ∣ a) (b : Nat) :
    (a+b)%d = b%d := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd ha, Nat.zero_add, Nat.mod_mod]

private theorem near_divisor_impossible {n A K v z d x G : Nat}
    (he : G + v = n*n+n+z) (hv : v%2 = 1) (hz : z = 0 ∨ z = 2)
    (hw : A*A + A + v + 2 ≤ K) (hk : K < d) (hd : d ∣ G)
    (hx : d ∣ x) (hleft : n ≤ x + A) (hright : x ≤ n + A) : False := by
  have hs : (n*n+n+z)%d = v := by
    rw [← he, mod_left_multiple hd, Nat.mod_eq_of_lt (by omega)]
  by_cases h : x ≤ n
  · let r := n-x
    have hnr : n = x + r := by dsimp [r]; omega
    have hr : r ≤ A := by dsimp [r]; omega
    have hr2 := Nat.mul_le_mul hr hr
    have hp := sq_parity r
    have hu : n*n+n+z = x*n + (r*x + (x + (r*r+r+z))) := by
      conv =>
        lhs
        rw [hnr, Nat.add_mul, Nat.mul_add r x r]
      rw [← hnr] -- x+r in x*n
      omega
    rw [hu, mod_left_multiple (Nat.dvd_mul_right_of_dvd hx n),
      mod_left_multiple (Nat.dvd_mul_left_of_dvd hx r), mod_left_multiple hx,
      Nat.mod_eq_of_lt (show r*r+r+z < d by omega)] at hs
    omega
  · let r := x-n
    have hnr : x = n + r := by dsimp [r]; omega
    have hr : r ≤ A := by dsimp [r]; omega
    have hr2 := Nat.mul_le_mul hr hr
    have hp := sq_parity r
    have hu : r*x + (n*n+n+z+r) = x*n + (x+(r*r+z)) := by
      rw [hnr, Nat.mul_add r n r, Nat.add_mul]
      omega
    have hm := congrArg (fun y : Nat => y%d) hu
    change (r*x+(n*n+n+z+r))%d = (x*n+(x+(r*r+z)))%d at hm
    rw [mod_left_multiple (Nat.dvd_mul_left_of_dvd hx r),
      mod_left_multiple (Nat.dvd_mul_right_of_dvd hx n), mod_left_multiple hx,
      Nat.mod_eq_of_lt (show r*r+z<d by omega), Nat.add_mod, hs,
      Nat.mod_eq_of_lt (show r<d by omega), Nat.mod_eq_of_lt (show v+r<d by omega)] at hm
    omega


def Units (n j K : Nat) : Prop := ∀ i, i < K → jump n (j+i) = 1

private theorem units_fuel {n j K : Nat} (h : Units n j K)
    (r : Nat) (hr : r ≤ K) : fuel n (j+r) = fuel n j - r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, advance, ih (by omega), h r (by omega)]
    omega

private theorem no_hit {n j K G d : Nat}
    (hu : Units n j K) (hf : K ≤ fuel n j)
    (hG : G+1 = centre n j ∨ G = centre n j+1)
    (hdiv : d ∣ G) (hd : 1 < d)
    (r : Nat) (hr : r < K) (hit : d ∣ fuel n j - r) : False := by
  let t := n+1+(j+r)
  have ht : 1 ≤ t := by dsimp [t]; omega
  have he := hu r hr
  have hg : Nat.gcd (fuel n j - r) (t*t-1) = 1 := by
    unfold jump takeStep at he
    rw [units_fuel hu r (by omega), if_neg (by omega)] at he
    exact he
  have hdt : d ∣ (t-1)*(t+1) := by
    have e := Nat.dvd_sub hdiv hit
    unfold centre at hG
    rcases hG with hG|hG
    · have h1 : G-(fuel n j-r) = t-1 := by dsimp [t]; omega
      rw [h1] at e
      exact Nat.dvd_mul_right_of_dvd e _
    · have h1 : G-(fuel n j-r) = t+1 := by dsimp [t]; omega
      rw [h1] at e
      exact Nat.dvd_mul_left_of_dvd e _
  have e : (t-1)*(t+1) = t*t-1 := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  rw [e] at hdt
  have hbad := Nat.dvd_gcd hit hdt
  rw [hg] at hbad
  have := Nat.dvd_one.mp hbad
  omega

private theorem exceeds_window {n j K G d : Nat}
    (hu : Units n j K) (hf : K ≤ fuel n j)
    (hG : G+1 = centre n j ∨ G = centre n j+1)
    (hdiv : d ∣ G) (hd : 1 < d) : K < d := by
  by_cases hh : d ≤ K
  · have hmod := Nat.mod_lt (fuel n j) (show 0<d by omega)
    have h := Nat.mod_add_div (fuel n j) d
    have hit : d ∣ fuel n j - fuel n j % d := ⟨fuel n j / d, by omega⟩
    exact False.elim (no_hit hu hf hG hdiv hd _ (by omega) hit)
  · omega

private theorem later_clock {n j K G d x : Nat}
    (hu : Units n j K) (hf : K ≤ fuel n j)
    (hG : G+1 = centre n j ∨ G = centre n j+1)
    (hdiv : d ∣ G) (hd : 1 < d) (hx : d ∣ x)
    (hx0 : n + 1 + j + 1 ≤ x) : n + K ≤ x := by
  by_cases hh : x < n+K
  · exfalso
    have hdiff := Nat.dvd_sub hdiv hx
    unfold centre at hG
    rcases hG with hG|hG
    · let r := x+1-(n+1+j)
      have hr : r < K := by dsimp [r]; omega
      have e : G-x = fuel n j - r := by dsimp [r]; omega
      rw [e] at hdiff
      exact no_hit hu hf (Or.inl hG) hdiv hd r hr hdiff
    · let r := x-1-(n+1+j)
      have hr : r < K := by dsimp [r]; omega
      have e : G-x = fuel n j - r := by dsimp [r]; omega
      rw [e] at hdiff
      exact no_hit hu hf (Or.inr hG) hdiv hd r hr hdiff
  · omega


/-- The numerical conditions use ordinary natural number arithmetic.
    The first j steps have bounded LCM and the next K are unit steps. -/
structure WindowScale (n j K X A : Nat) : Prop where
  input : 2 ≤ n
  margin : j+1 ≤ A
  half : n ≤ K+K+A+A+A
  third : n+1+j+1 ≤ K+K+K+3
  divisor : A*A + A + j*X + 3 ≤ K
  loss : j*X+2 ≤ n
  fuelEnough : j*X+K+1 ≤ n*n
  product : (n+1)*(n+1) + (n+1)*(n+1) ≤ (n+K)*(n+K)

private theorem other_factor_large {n A G d q : Nat}
    (hv : n*n < G) (he : G = d*q) (hd : d+A < n) :
    n+A < q := by
  by_cases h : q ≤ n+A
  · have hs := Nat.mul_le_mul_right n (show d+A ≤ n by omega)
    rw [Nat.add_mul] at hs
    have hu := Nat.mul_le_mul_left A (show d ≤ n by omega)
    rw [Nat.mul_comm A d] at hu
    have hq := Nat.mul_le_mul_left d h
    rw [Nat.mul_add] at hq
    omega
  · omega

set_option maxHeartbeats 600000 in
theorem window_prime {n j K X A G : Nat}
    (hw : WindowScale n j K X A) (hm : prefixLCM n j ≤ X)
    (hu : Units n j K)
    (hG : G+1 = centre n j ∨ G = centre n j+1) :
    IsPrime G := by
  have hn := hw.input
  have h1 := hw.loss
  have h2 := hw.fuelEnough
  have h3 := hw.margin
  have h4 := hw.half
  have h5 := hw.divisor
  have he := bounded_prefix_fuel hm j (Nat.le_refl j)
  have hlo : n*n+1 ≤ centre n j := by unfold centre; omega
  have hf : K ≤ fuel n j := by omega
  have hc := centre_even (by omega : 0 < fuel n j)
  have hfu := fuel_upper n j
  have hs : centre n j ≤ n*n+n := by unfold centre; omega
  have hn2 := Nat.mul_le_mul hn hn
  have hmin : n*n < G := by unfold centre at hG; omega
  have hmax : G < (n+1)*(n+1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  apply small_divisor_test (n := n) (by omega) hmax
  intro d hd hdn hdiv
  have hk := exceeds_window hu hf hG hdiv hd
  let v := n*n+n - centre n j + 1
  have hv : v % 2 = 1 := by
    dsimp [v]
    have := sq_parity n
    omega
  have hv' : v ≤ j*X+1 := by dsimp [v]; unfold centre; omega
  have hnf : ∀ x : Nat, d ∣ x → n ≤ x + A → x ≤ n + A → False := by
    intro x hdx xl xr
    rcases hG with hG | hG
    · exact near_divisor_impossible (z := 0) (n:=n)
        (by dsimp [v]; omega) hv (Or.inl rfl) (by omega) hk hdiv hdx xl xr
    · exact near_divisor_impossible (z := 2) (n:=n)
        (by dsimp [v]; omega) hv (Or.inr rfl) (by omega) hk hdiv hdx xl xr
  have dd : d ∣ d+d := Nat.dvd_add (Nat.dvd_refl d) (Nat.dvd_refl d)
  have ddd : d ∣ d+d+d := Nat.dvd_add dd (Nat.dvd_refl d)
  have h6 := hw.third
  have hh3 := later_clock hu hf hG hdiv hd ddd (by omega)
  have hdx : n+A < d+d := by
    by_cases h : d+d ≤ n+A
    · exact False.elim (hnf (d+d) dd (by omega) h)
    · omega
  have hds : d+A < n := by
    by_cases h : n ≤ d+A
    · exact False.elim (hnf d (Nat.dvd_refl d) h (by omega))
    · omega
  obtain ⟨q,hq⟩ := hdiv
  have hq0 := other_factor_large hmin hq hds
  have dvdQ : q ∣ G := ⟨d, by rw [Nat.mul_comm, ← hq]⟩
  have hw1 := later_clock hu hf hG (show d ∣ G from ⟨q,hq⟩) hd dd (by omega)
  have hw2 := later_clock hu hf hG dvdQ (by omega) (Nat.dvd_refl q) (by omega)
  have hp := Nat.mul_le_mul hw1 hw2
  rw [Nat.add_mul d d q, ← hq] at hp
  have := hw.product
  omega

theorem pair_from_window {n j K X A : Nat}
    (hw : WindowScale n j K X A)
    (hm : prefixLCM n j ≤ X) (hu : Units n j K) :
    ∃ p : Nat, n < p ∧ IsPrime p ∧ IsPrime (p+2) := by
  have hm1 := bounded_prefix_fuel hm j (Nat.le_refl j)
  have hn := hw.input
  have hs := hw.loss
  have hn2 := Nat.mul_le_mul hn hn
  have hn3 := Nat.mul_le_mul_right n hn
  rw [Nat.two_mul] at hn3
  have hl : n+2 ≤ centre n j := by unfold centre; omega
  refine ⟨centre n j-1, by omega, ?_, ?_⟩
  · exact window_prime hw hm hu (Or.inl (by omega))
  · exact window_prime hw hm hu (Or.inr (by omega))

def UnboundedWindows : Prop :=
  ∀ b : Nat, ∃ n j K X A : Nat, b ≤ n ∧ WindowScale n j K X A ∧
    prefixLCM n j ≤ X ∧ Units n j K

theorem twins_of_windows (h : UnboundedWindows) : InfinitelyManyTwins := by
  intro b
  obtain ⟨n,j,K,X,A,hl,hw,hm,hu⟩ := h b
  obtain ⟨p,hp,h1,h2⟩ := pair_from_window hw hm hu
  exact ⟨p, by omega, h1, h2⟩

#print axioms centre_even
#print axioms window_prime
#print axioms pair_from_window
#print axioms twins_of_windows
end TwinReduction


namespace TwinReduction

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
/-- For n = 64 just 29 steps suffice to deduce primality from the subtractions. -/
theorem finite_window_example : IsPrime 4157 ∧ IsPrime 4159 := by
  have hw : WindowScale 64 1 28 3 3 := by constructor <;> decide +kernel
  have hm : prefixLCM 64 1 ≤ 3 := by decide +kernel
  have hu : Units 64 1 28 := by unfold Units; decide +kernel
  exact ⟨window_prime hw hm hu (Or.inl (by decide +kernel)),
    window_prime hw hm hu (Or.inr (by decide +kernel))⟩

#print axioms finite_window_example
end TwinReduction

/-!
  A barrier modulo 3. We consider the height initially and after each
  nonunit subtraction. The conclusion applies to all genuine inputs and
  requires no assumption about the frequency of small LCMs.
-/
namespace TwinReduction

def height (n j : Nat) := centre n j + (n+j)

def Blocked (v : Nat) : Prop :=
  v%3 = 2 ∧ ∀ p : Nat, IsPrime p → p%3 = 1 → ¬ p ∣ v*v-4

private theorem event_data {n j : Nat} (he : 1 < jump n j) :
    0 < fuel n j ∧ jump n j ≤ fuel n j ∧ jump n j % 2 = 1 ∧
    jump n j ∣ fuel n j ∧ jump n j ∣ (n+1+j)*(n+1+j)-1 := by
  have hp : 0 < fuel n j := by
    by_cases h : fuel n j = 0
    · simp [jump, takeStep, h] at he
    · omega
  refine ⟨hp, jump_fits n j hp, parity_of_step hp (centre_even hp), ?_, ?_⟩
  · unfold jump takeStep
    rw [if_neg (by omega)]
    exact Nat.gcd_dvd_left _ _
  · unfold jump takeStep
    rw [if_neg (by omega)]
    exact Nat.gcd_dvd_right _ _

private theorem square_mod_sub {t b d : Nat} (ht : b ≤ t)
    (h : (t*t)%d = b%d) : d ∣ t*t - b := by
  have hm : t ≤ t*t := by
    cases t with
    | zero => simp
    | succ t =>
      have e := Nat.mul_le_mul_left (t+1) (show 1 ≤ t+1 by omega)
      rw [Nat.mul_one] at e
      exact e
  have h1 := Nat.mod_add_div (t*t) d
  have h2 := Nat.mod_add_div b d
  have h3 := Nat.dvd_sub (Nat.dvd_mul_right d (t*t/d)) (Nat.dvd_mul_right d (b/d))
  have ee : d*(t*t/d) - d*(b/d) = t*t-b := by omega
  rwa [ee] at h3

private theorem shift_square {x d : Nat} (hx : 1 ≤ x)
    (hd : d ∣ (x+d)*(x+d)-1) : d ∣ x*x-1 := by
  have ht : 1*1 ≤ (x+d)*(x+d) := Nat.mul_le_mul (by omega) (by omega)
  have he : (x+d)*(x+d) = ((x+d)*(x+d)-1)+1 := by omega
  have hu : ((x+d)*(x+d))%d = 1%d := by
    conv => lhs; arg 1; rw [he]
    exact mod_left_multiple hd _
  apply square_mod_sub hx
  rw [Nat.mul_mod, ← hu, Nat.mul_mod (x+d), Nat.add_comm x d,
    mod_left_multiple (Nat.dvd_refl d)]

/-- The least divisor of the final GCD bounds the length of the phase. -/
theorem phase_divisor {n j K : Nat} (hu : Units n j K)
    (he : 1 < jump n (j+K)) (d : Nat) (hd : 1 < d)
    (hdv : d ∣ jump n (j+K)) : K < d := by
  by_cases hh : d ≤ K
  · obtain ⟨hp, _, _, h1, h2⟩ := event_data he
    let r := K-d
    let t := n+1+(j+r)
    have hclock : n+1+(j+K) = t + d := by dsimp [t,r]; omega
    rw [hclock] at h2
    have ht := shift_square (show 1 ≤ t by dsimp [t]; omega) (Nat.dvd_trans hdv h2)
    have hf : fuel n (j+r) = fuel n (j+K) + d := by
      rw [units_fuel hu r (by dsimp [r]; omega), units_fuel hu K (by omega)]
      rw [units_fuel hu K (by omega)] at hp
      dsimp [r]
      omega
    have ha : d ∣ fuel n (j+r) := by
      rw [hf]
      exact Nat.dvd_add (Nat.dvd_trans hdv h1) (Nat.dvd_refl d)
    have w := hu r (by dsimp [r]; omega)
    unfold jump takeStep at w
    rw [if_neg (by omega)] at w
    have gg := Nat.dvd_gcd ha ht
    change d ∣ Nat.gcd (fuel n (j+r)) ((n+1+(j+r))*(n+1+(j+r))-1) at gg
    rw [w] at gg
    have := Nat.dvd_one.mp gg
    omega
  · omega

theorem phase_balance {n j K : Nat} (hu : Units n j K)
    (he : 1 < jump n (j+K)) :
    height n (j+K+1) + jump n (j+K) = height n j + K+2 ∧
    height n (j+K+1) ≤ height n j + 1 := by
  have hh := phase_divisor hu he _ he (Nat.dvd_refl _)
  obtain ⟨hp, hfit, _⟩ := event_data he
  rw [units_fuel hu K (by omega)] at hp hfit
  unfold height centre
  rw [advance, units_fuel hu K (by omega)]
  omega

theorem rising_prime {n j K : Nat} (hu : Units n j K)
    (he : 1 < jump n (j+K)) (hr : height n j < height n (j+K+1)) :
    jump n (j+K) = K+1 ∧ IsPrime (K+1) ∧
    K+1 ∣ height n j * height n j - 4 := by
  obtain ⟨hb, hb'⟩ := phase_balance hu he
  have hd : jump n (j+K) = K+1 := by omega
  refine ⟨hd, ⟨by omega, ?_⟩, ?_⟩
  · intro d hdv
    by_cases h : d = 1
    · exact Or.inl h
    · have hle := Nat.le_of_dvd (show 0<K+1 by omega) hdv
      have hz : d ≠ 0 := by
        intro h0
        rw [h0] at hdv
        simp at hdv
      rw [← hd] at hdv
      have hg := phase_divisor hu he d (by omega) hdv
      exact Or.inr (by omega)
  · obtain ⟨hp, hf, _, ha, ht⟩ := event_data he
    rw [hd] at ha ht hf
    let t := n + 1 + (j+K)
    have ht' : 1*1 ≤ t*t := Nat.mul_le_mul (by dsimp [t]; omega) (by dsimp [t]; omega)
    have hm : (t*t)%(K+1) = 1%(K+1) := by
      have ez : t*t = (t*t-1)+1 := by omega
      conv => lhs; arg 1; rw [ez]
      exact mod_left_multiple ht _
    have hx : K+1 ∣ fuel n j + 1 := by
      have hh := Nat.dvd_add ha (Nat.dvd_refl (K+1))
      rw [units_fuel hu K (by omega)] at hp hh
      rwa [show fuel n j-K+(K+1) = fuel n j+1 by omega] at hh
    have hy : height n j + 2*(K+1) = fuel n j + 1 + 2*t := by
      dsimp [t,height,centre]
      omega
    have hw : (height n j)%(K+1) = (2*t)%(K+1) := by
      have ha' := congrArg (fun z : Nat => z%(K+1)) hy
      change (height n j + 2*(K+1))%(K+1) = (fuel n j + 1 + 2*t)%(K+1) at ha'
      rwa [Nat.add_comm (height n j), mod_left_multiple (Nat.dvd_mul_left _ _),
        mod_left_multiple hx] at ha'
    have h4 : 4 ≤ height n j := by
      rw [units_fuel hu K (by omega)] at hf
      unfold height centre
      omega
    apply square_mod_sub h4
    rw [Nat.mul_mod, hw, ← Nat.mul_mod]
    have eq1 : 2*t*(2*t) = 4*(t*t) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm t 2, ← Nat.mul_assoc 2 2]
    rw [eq1, Nat.mul_mod, hm, ← Nat.mul_mod, Nat.mul_one]


private theorem forced_three {n j : Nat}
    (hu : 0 < fuel n j) (hf : fuel n j % 3 = 0)
    (ht : (n+1+j)%3 = 2) : 1 < jump n j := by
  let t := n+1+j
  have ha : 3 ∣ fuel n j := Nat.dvd_iff_mod_eq_zero.mpr hf
  have hq : 3 ∣ t*t - 1 := by
    apply square_mod_sub (show 1 ≤ t by dsimp [t]; omega)
    rw [Nat.mul_mod, show t%3 = 2 from ht]
  have hg := Nat.dvd_gcd ha hq
  have hp := jump_positive n j
  have he : jump n j = Nat.gcd (fuel n j) (t*t-1) := by
    unfold jump takeStep
    rw [if_neg (by omega)]
  rw [← he] at hg
  have := Nat.le_of_dvd hp hg
  omega

/-- If a step crosses a forbidden level and leaves positive fuel, the clock
    forces the height back down immediately. -/
theorem rise_then_three_mod {n j K : Nat} (hu : Units n j K)
    (he : 1 < jump n (j+K)) (hr : height n j < height n (j+K+1))
    (hv : height n j % 3 = 2) (hnot : (K+1)%3 ≠ 1) :
    fuel n (j+K+1) = 0 ∨ 1 < jump n (j+K+1) := by
  obtain ⟨hd, hp, hm⟩ := rising_prime hu he hr
  obtain ⟨hpos, hfit, ho, ha, _⟩ := event_data he
  rw [hd] at ho ha hfit
  have hafter : fuel n (j+K+1) = fuel n (j+K) - (K+1) := by rw [advance, hd]
  have hbase := units_fuel hu K (by omega)
  have hmod : 3 ∣ K+1 → fuel n (j+K)%3 = 0 := by
    intro h3
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h3 ha)
  have hc : 3 ≤ K → centre n j %3 = 0 := by
    intro hK
    by_cases h : centre n j %3 = 1
    · have hG : centre n j-1+1 = centre n j := by unfold centre; omega
      have hh := exceeds_window hu (by omega) (Or.inl hG)
        (show 3 ∣ centre n j-1 by omega) (by omega)
      omega
    · by_cases h' : centre n j %3 = 2
      · have hh := exceeds_window hu (by omega) (Or.inr rfl)
          (show 3 ∣ centre n j+1 by omega) (by omega)
        omega
      · omega
  by_cases hz : fuel n (j+K+1) = 0
  · exact Or.inl hz
  · right
    have hh : fuel n (j+K+1)%3 = 0 ∧ (n+1+(j+K+1))%3 = 2 := by
      unfold height centre at hv
      unfold centre at hc
      by_cases h3 : 3 ∣ K+1
      · have := hmod h3
        omega
      · have := hc (by omega)
        omega
    exact forced_three (by omega) hh.1 hh.2

theorem rise_then_three {n j K : Nat} (hu : Units n j K)
    (he : 1 < jump n (j+K)) (hr : height n j < height n (j+K+1))
    (hv : Blocked (height n j)) :
    fuel n (j+K+1) = 0 ∨ 1 < jump n (j+K+1) := by
  obtain ⟨_, hp, hm⟩ := rising_prime hu he hr
  exact rise_then_three_mod hu he hr hv.1 (fun h => hv.2 _ hp h hm)

private def SafeHeight (n j B : Nat) : Prop :=
  height n j ≤ B ∨ (height n j = B+1 ∧
   (fuel n j = 0 ∨ 1 < jump n j))

private theorem protected_phase {n j K B : Nat} (hb : Blocked B)
    (hs : SafeHeight n j B) (hu : Units n j K)
    (he : 1 < jump n (j+K)) : SafeHeight n (j+K+1) B := by
  obtain ⟨hbal, hup⟩ := phase_balance hu he
  rcases hs with h | ⟨h,hh⟩
  · by_cases hx : height n (j+K+1) ≤ B
    · exact Or.inl hx
    · have h0 : height n j = B := by omega
      rw [← h0] at hb
      exact Or.inr ⟨by omega, rise_then_three hu he (by omega) hb⟩
  · obtain ⟨hp, _, ho, _⟩ := event_data he
    have hx : K = 0 := by
      rcases hh with hh | hh
      · rw [units_fuel hu K (by omega), hh] at hp
        omega
      · by_cases hk : K = 0
        · exact hk
        · have e := hu 0 (by omega)
          simp at e
          omega
    exact Or.inl (by omega)

private theorem reach_height (n i B : Nat) (hb : Blocked B)
    (hi : height n i ≤ B) (r : Nat) :
    ∃ j K, i ≤ j ∧ j+K = i+r ∧ Units n j K ∧ SafeHeight n j B := by
  induction r with
  | zero => exact ⟨i, 0, Nat.le_refl _, rfl, fun _ h => by omega, Or.inl hi⟩
  | succ r ih =>
    obtain ⟨j,K,h1,h2,hu,hs⟩ := ih
    by_cases he : jump n (j+K) = 1
    · refine ⟨j, K+1, h1, by omega, ?_, hs⟩
      intro q hq
      by_cases h : q = K
      · rwa [h]
      · exact hu q (by omega)
    · have := jump_positive n (j+K)
      exact ⟨j+K+1, 0, by omega, by omega, fun _ h => by omega,
        protected_phase hb hs hu (by omega)⟩

theorem height_barrier {n i k B : Nat} (hb : Blocked B)
    (hi : height n i ≤ B) (hik : i ≤ k) (he : 1 < jump n k) :
    height n (k+1) ≤ B+1 := by
  obtain ⟨j,K,_,hs,hu,h⟩ := reach_height n i B hb hi (k-i)
  have h2 : k = j+K := by omega
  rw [h2] at he ⊢
  rcases protected_phase hb h hu he with hh | ⟨hh,_⟩ <;> omega

#print axioms phase_divisor
#print axioms rising_prime
#print axioms height_barrier
end TwinReduction

/-!
  An elementary criterion in terms of total loss. The cost bounds the
  loss from below for a rise across a level with no immediate descent.
-/
namespace TwinReduction

def loss (n : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => loss n j + (jump n j - 1)

/-- Padding the sequence with ones after zero leaves the total loss unchanged. -/
def totalLoss (n : Nat) := loss n (n*n)

def price (v : Nat) : Nat :=
  if v%3 = 0 then 4
  else if v%3 = 1 then 2
  else if (v%7 * (v%7))%7 = 4 then 6 else 12

def budget : Nat → Nat
  | 0 => 0
  | v+1 => budget v + price v

private theorem price_period (v : Nat) : price (v+21) = price v := by
  unfold price
  rw [show (v+21)%3 = v%3 by omega, show (v+21)%7 = v%7 by omega]

theorem budget_period (v : Nat) : budget (v+21) = budget v + 114 := by
  induction v with
  | zero => decide +kernel
  | succ v ih =>
    rw [show v+1+21=v+21+1 by omega, budget, price_period, ih, show budget (v+1)=budget v+price v from rfl]
    omega

private theorem first_prices :
    ∀ x : Fin 21, 21*budget x.val ≤ 114*x.val ∧
      114*x.val ≤ 21*budget x.val + 282 := by
  decide +kernel

theorem budget_bounds (v : Nat) :
    21*budget v ≤ 114*v ∧ 114*v ≤ 21*budget v + 282 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases h : v < 21
    · exact first_prices ⟨v,h⟩
    · have h1 := ih (v-21) (by omega)
      have h2 := budget_period (v-21)
      rw [show v-21+21=v by omega] at h2
      omega

private theorem budget_mono {a b : Nat} (h : a ≤ b) : budget a ≤ budget b := by
  induction b with
  | zero => rw [show a=0 by omega]; exact Nat.le_refl _
  | succ b ih =>
    by_cases hh : a = b+1
    · rw [hh]; exact Nat.le_refl _
    · have := ih (by omega)
      rw [show budget (b+1)=budget b+price b from rfl]
      omega

private theorem price_fits {v p : Nat} (hv : 4 ≤ v) (hd : 1 < p)
    (ho : p%2 = 1) (hm : p ∣ v*v-4) (hx : v%3 = 2 → p%3 = 1) :
    price v ≤ p-1 := by
  have hh : 4*4 ≤ v*v := Nat.mul_le_mul hv hv
  have hz : v*v = (v*v-4)+4 := by omega
  have hp : (v*v)%p = 4%p := by
    conv => lhs; arg 1; rw [hz]
    exact mod_left_multiple hm _
  rw [Nat.mul_mod] at hp
  unfold price
  split
  next h =>
    by_cases h3 : p=3
    · subst p
      rw [h] at hp
      omega
    · omega
  next h =>
    split
    next => omega
    next h1 =>
      have h2 := hx (by omega)
      split
      next => omega
      next h7 =>
        by_cases e : p=7
        · subst p
          exact False.elim (h7 hp)
        · omega

private theorem pay_or_recoil {n j K : Nat} (hu : Units n j K)
    (he : 1 < jump n (j+K)) (hr : height n j < height n (j+K+1)) :
    price (height n j) ≤ jump n (j+K) - 1 ∨
    (fuel n (j+K+1) = 0 ∨ 1 < jump n (j+K+1)) := by
  obtain ⟨hd, hp, hm⟩ := rising_prime hu he hr
  obtain ⟨hpos, hfit, ho, _⟩ := event_data he
  rw [hd] at ho hfit
  have hv : 4 ≤ height n j := by
    rw [units_fuel hu K (by omega)] at hfit
    unfold height centre
    omega
  by_cases ha : height n j %3 = 2 → (K+1)%3 = 1
  · left
    rw [hd]
    exact price_fits hv (by omega) ho hm ha
  · right
    apply rise_then_three_mod hu he hr
    · by_cases h : height n j %3 = 2
      · exact h
      · exact False.elim (ha fun h' => False.elim (h h'))
    · exact fun h => ha (fun _ => h)


private theorem units_loss {n j K : Nat} (hu : Units n j K) :
    loss n (j+K) = loss n j := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h := ih (fun q hq => hu q (by omega))
    rw [← Nat.add_assoc, loss, h, hu K (by omega)]
    rfl

private def Paid (n j : Nat) : Prop :=
  budget (height n j) ≤ budget (height n 0) + loss n j ∨
    (budget (height n j - 1) ≤ budget (height n 0) + loss n j ∧
     (fuel n j = 0 ∨ 1 < jump n j))

private theorem paid_phase {n j K : Nat} (hp : Paid n j)
    (hu : Units n j K) (he : 1 < jump n (j+K)) : Paid n (j+K+1) := by
  obtain ⟨hb, hb'⟩ := phase_balance hu he
  have hw : loss n (j+K+1) = loss n j + (jump n (j+K)-1) := by
    rw [loss, units_loss hu]
  rcases hp with hp | ⟨hp, hstop⟩
  · by_cases hr : height n j < height n (j+K+1)
    · have hstep : height n (j+K+1) = height n j + 1 := by omega
      rcases pay_or_recoil hu he hr with hf | hf
      · left
        rw [hstep, budget]
        omega
      · right
        refine ⟨?_, hf⟩
        rw [hstep, Nat.add_sub_cancel]
        omega
    · have hm := budget_mono (Nat.le_of_not_gt hr)
      exact Or.inl (by omega)
  · obtain ⟨hpos, _, ho, _⟩ := event_data he
    have hz : K = 0 := by
      rcases hstop with hstop | hstop
      · rw [units_fuel hu K (by omega), hstop] at hpos
        omega
      · by_cases hh : K = 0
        · exact hh
        · have e := hu 0 (by omega)
          simp at e
          omega
    have hm := budget_mono (show height n (j+K+1) ≤ height n j - 1 from by omega)
    exact Or.inl (by omega)

private theorem paid_prefix (n b : Nat) :
    ∃ j K, j+K=b ∧ Units n j K ∧ Paid n j ∧
      fuel n j + j + loss n j = n*n-1 := by
  induction b with
  | zero =>
    exact ⟨0, 0, rfl, fun _ h => by omega, Or.inl (Nat.le_refl _), rfl⟩
  | succ b ih =>
    obtain ⟨j,K,hb,hu,hp,hf⟩ := ih
    by_cases he : jump n (j+K) = 1
    · refine ⟨j,K+1,by omega,?_,hp,hf⟩
      intro q hq
      by_cases h : q=K
      · rwa [h]
      · exact hu q (by omega)
    · have h1 := jump_positive n (j+K)
      have hd : 1 < jump n (j+K) := by omega
      refine ⟨j+K+1, 0, by omega, fun _ h => by omega, paid_phase hp hu hd, ?_⟩
      obtain ⟨hpos, hfit, _⟩ := event_data hd
      rw [units_fuel hu K (by omega)] at hpos hfit
      rw [advance, units_fuel hu K (by omega), loss, units_loss hu]
      omega

/-- Index of the last jump, with j = 0 if there are no jumps. -/
theorem last_event_data (n : Nat) :
    ∃ j, (∀ i, j ≤ i → jump n i = 1) ∧
      fuel n j + j + totalLoss n = n*n-1 ∧ 38*j ≤ 45*totalLoss n + 132 := by
  obtain ⟨j,K,hb,hu,hp,hf⟩ := paid_prefix n (n*n)
  have he : totalLoss n = loss n j := by
    unfold totalLoss
    rw [← hb]
    exact units_loss hu
  rw [he]
  refine ⟨j, ?_, hf, ?_⟩
  · intro i hi
    by_cases h : i < n*n
    · have hq := hu (i-j) (by omega)
      rwa [show j+(i-j)=i by omega] at hq
    · have hx := fuel_upper n i
      have hh : fuel n i = 0 := by omega
      simp [jump,takeStep,hh]
  · have hh : height n j + loss n j = height n 0 + j := by
      unfold height centre
      rw [show fuel n 0=n*n-1 from rfl]
      omega
    have hu0 := (budget_bounds (height n 0)).1
    rcases hp with hp | ⟨hp,_⟩
    · have hl := (budget_bounds (height n j)).2
      omega
    · have hl := (budget_bounds (height n j-1)).2
      omega

/-- A finite sufficient inequality for total loss. -/
theorem pair_from_loss {n : Nat} (hn : 2 ≤ n)
    (h : 83*totalLoss n + 38*n + 170 ≤ 38*(n*n)) :
    ∃ p : Nat, n < p ∧ IsPrime p ∧ IsPrime (p+2) := by
  obtain ⟨j,hj,hf,hb⟩ := last_event_data n
  exact prime_pair_of_tail hn hj (by omega)

theorem pair_from_five_elevenths {n : Nat} (hn : 144 ≤ n)
    (h : 11*totalLoss n ≤ 5*(n*n)) :
    ∃ p : Nat, n < p ∧ IsPrime p ∧ IsPrime (p+2) := by
  have hh := Nat.mul_le_mul_right n hn
  apply pair_from_loss (by omega)
  omega

/-- The outstanding hypothesis appears explicitly as the argument h. -/
theorem twins_of_five_elevenths
    (h : ∀ b : Nat, ∃ n : Nat, b < n ∧ 11*totalLoss n ≤ 5*(n*n)) :
    InfinitelyManyTwins := by
  intro b
  obtain ⟨n,hb,hl⟩ := h (b+144)
  obtain ⟨p,hp,h1,h2⟩ := pair_from_five_elevenths (by omega) hl
  exact ⟨p, by omega, h1, h2⟩

#print axioms last_event_data
#print axioms pair_from_loss
#print axioms twins_of_five_elevenths
end TwinReduction

/-!
  A criterion for any fixed threshold below one half.
  We count the rises that necessarily incur a large loss.
-/
namespace TwinReduction
namespace Filtered
open Classical
noncomputable section

private theorem factor {p x y : Nat} (hp : IsPrime p) (h : p ∣ x*y) :
    p ∣ x ∨ p ∣ y := by
  rcases hp.2 (Nat.gcd p x) (Nat.gcd_dvd_left _ _) with e | e
  · have hg := Nat.dvd_gcd (Nat.dvd_mul_right p y) h
    rw [Nat.gcd_mul_right, e, Nat.one_mul] at hg
    exact Or.inr hg
  · have hd := Nat.gcd_dvd_right p x
    rw [e] at hd
    exact Or.inl hd

/-- A period with redundant composite factors. -/
def period : Nat → Nat
  | 0 => 3
  | r+1 => period r * (6*r+7)

def weight : Nat → Nat
  | 0 => 1
  | r+1 => weight r * (6*r+5)

private theorem periods_pos (r : Nat) : 0 < period r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [period]
    exact Nat.mul_pos ih (by omega)

private theorem weights_pos (r : Nat) : 0 < weight r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [weight]
    exact Nat.mul_pos ih (by omega)

private theorem prev (r : Nat) : 3 ∣ period r := by
  induction r with
  | zero => exact Nat.dvd_refl 3
  | succ r ih =>
    rw [period]
    exact Nat.dvd_trans ih (Nat.dvd_mul_right _ _)

private theorem incl {p : Nat} (hp : IsPrime p) (a : p%3=1) (b : p%2=1)
    (r : Nat) (hc : p ≤ 6*r+1) : p ∣ period r := by
  have hp2 := hp.1
  induction r with
  | zero => omega
  | succ r ih =>
    rw [period]
    by_cases h : p ≤ 6*r+1
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_right _ _)
    · rw [show p=6*r+7 by omega]
      exact Nat.dvd_mul_left _ _

private theorem excl {p : Nat} (hp : IsPrime p) (r : Nat) (hc : 6*r+3 < p) :
    ¬p ∣ period r := by
  induction r with
  | zero =>
    intro h
    change p ∣ 3 at h
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  | succ r ih =>
    rw [period]
    intro h
    rcases factor hp h with h | h
    · exact ih (by omega) h
    · have := Nat.le_of_dvd (show 0<6*r+7 by omega) h
      omega

def Good (r v : Nat) : Prop :=
  v%3 = 2 ∧ ∀ p : Nat, IsPrime p → p%3=1 → p%2=1 → p ≤ 6*r+1 →
    (¬p ∣ v-2 ∧ ¬p ∣ v+2)

def hit (r v : Nat) : Nat := if Good r v then 1 else 0

private theorem good_lift {r v : Nat} (h : Good r v) (i : Nat) :
    Good r (v+i*period r) := by
  have h2 := h.1
  constructor
  · rw [Nat.add_comm v, mod_left_multiple (Nat.dvd_trans (prev r) (Nat.dvd_mul_left _ _))]
    exact h2
  intro p hp a b hc
  have hd := Nat.dvd_trans (incl hp a b r hc) (Nat.dvd_mul_left (period r) i)
  rw [show v+i*period r-2 = v-2+i*period r by omega,
      show v+i*period r+2 = v+2+i*period r by omega,
      ← Nat.dvd_add_iff_left hd, ← Nat.dvd_add_iff_left hd]
  exact h.2 p hp a b hc

private theorem good_next {r v : Nat} (h : Good r v)
    (h' : IsPrime (6*r+7) → ¬(6*r+7) ∣ v-2 ∧ ¬(6*r+7) ∣ v+2) :
    Good (r+1) v := by
  refine ⟨h.1, ?_⟩
  intro p hp a b hc
  by_cases hh : p ≤ 6*r+1
  · exact h.2 _ hp a b hh
  · rw [show p=6*r+7 by omega] at hp ⊢
    exact h' hp

private def acc (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => acc f i + f i

private theorem acc_const (n k : Nat) : acc (fun _ => k) n = n*k := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc, ih, Nat.succ_mul]

private theorem acc_mono {f g : Nat → Nat} (n : Nat) (h : ∀ i, i<n → f i ≤ g i) :
    acc f n ≤ acc g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [acc, acc]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem acc_add (f g : Nat → Nat) (n : Nat) :
    acc (fun i => f i + g i) n = acc f n + acc g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [acc, ih]; omega

private theorem acc_mul (f : Nat → Nat) (n k : Nat) :
    acc (fun i => k*f i) n = k * acc f n := by
  induction n with
  | zero => simp [acc]
  | succ n ih => simp only [acc, ih, Nat.mul_add]

private theorem acc_cut (f : Nat → Nat) (a b : Nat) :
    acc f (a+b) = acc f a + acc (fun i => f (a+i)) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, acc, ih, show acc (fun i => f (a+i)) (b+1) =
           acc (fun i => f (a+i)) b + f (a+b) from rfl, Nat.add_assoc]

private theorem acc_block (f : Nat → Nat) (P q : Nat) :
    acc f (P*q) = acc (fun v => acc (fun i => f (v+i*P)) q) P := by
  induction q with
  | zero => simp [acc,acc_const]
  | succ q ih =>
    rw [Nat.mul_succ, acc_cut, ih]
    rw [Nat.mul_comm P q]
    conv =>
      rhs
      arg 1
      ext v
      rw [acc]
    rw [acc_add]
    simp only [Nat.add_comm (q*P)]

private def strike (p P a i : Nat) := if p ∣ a+i*P then 1 else 0

private theorem strike_bound {p P : Nat} (hp : IsPrime p) (hP : ¬p ∣ P) (a : Nat) :
    acc (strike p P a) p ≤ 1 := by
  have main (n : Nat) (hn : n ≤ p) :
      acc (strike p P a) n ≤ 1 ∧
        (acc (strike p P a) n = 0 ∨ ∃ i < n, p ∣ a+i*P) := by
    induction n with
    | zero => exact ⟨Nat.zero_le _,Or.inl rfl⟩
    | succ n ih =>
      obtain ⟨hb,he⟩ := ih (by omega)
      rw [acc, strike]
      split
      next h =>
        refine ⟨?_, Or.inr ⟨n,by omega,h⟩⟩
        rcases he with he | ⟨i,hi,hd⟩
        · omega
        · have e := Nat.dvd_sub h hd
          rw [Nat.add_sub_add_left, ← Nat.sub_mul] at e
          rcases factor hp e with e | e
          · have := Nat.le_of_dvd (show 0<n-i by omega) e
            omega
          · exact False.elim (hP e)
      next h =>
        refine ⟨by omega,?_⟩
        rcases he with he | ⟨i,hi,hd⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨i,by omega,hd⟩
  exact (main p (Nat.le_refl p)).1

private theorem many_lifts (r v : Nat) :
    (6*r+5)*hit r v ≤ acc (fun i => hit (r+1) (v+i*period r)) (6*r+7) := by
  let q := 6*r+7
  let f := fun i => hit (r+1) (v+i*period r)
  by_cases hv : Good r v
  · rw [hit, if_pos hv, Nat.mul_one]
    have h2 := hv.1
    by_cases hq : IsPrime q
    · have hP := excl hq r (by dsimp [q]; omega)
      have hl := strike_bound hq hP (v-2)
      have hr := strike_bound hq hP (v+2)
      have hw : q*1 ≤ acc f q + acc (strike q (period r) (v-2)) q +
                      acc (strike q (period r) (v+2)) q := by
        rw [← acc_const, ← acc_add, ← acc_add]
        apply acc_mono
        intro i hi
        dsimp [strike, f]
        split
        next => omega
        next hl =>
          split
          next => omega
          next hr =>
            have hh : Good (r+1) (v+i*period r) := by
              apply good_next (good_lift hv i)
              intro _
              rw [show v+i*period r-2 = v-2+i*period r by omega,
                  show v+i*period r+2 = v+2+i*period r by omega]
              exact ⟨hl,hr⟩
            rw [hit,if_pos hh]
            omega
      change 6*r+5 ≤ acc f q
      dsimp [q] at *
      omega
    · have hb : q*1 ≤ acc f q := by
        rw [← acc_const]
        apply acc_mono
        intro i _
        have hh := good_next (good_lift hv i) (fun h => False.elim (hq h))
        simp [f,hit,hh]
      change 6*r+5 ≤ acc f q
      dsimp [q] at *
      omega
  · rw [hit, if_neg hv, Nat.mul_zero]
    exact Nat.zero_le _

private theorem base_filter (v : Nat) : Good 0 v ↔ v%3=2 := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h,?_⟩
    intro p hp a b hc
    have := hp.1
    omega

private theorem survivors (r a : Nat) :
    weight r ≤ acc (fun i => hit r (a+i)) (period r) := by
  induction r with
  | zero =>
    simp only [period,weight,acc,hit,base_filter]
    split <;> split <;> split <;> omega
  | succ r ih =>
    rw [period, acc_block, weight, Nat.mul_comm (weight r)]
    apply Nat.le_trans (Nat.mul_le_mul_left (6*r+5) ih)
    rw [← acc_mul]
    apply acc_mono
    intro i hi
    simp only [← Nat.add_assoc]
    exact many_lifts r (a+i)

private theorem sq_filter (r : Nat) :
    period r * period r ≤ 9 * (weight r * weight r) * (6*r+1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h : (6*r+1)*(6*r+7) ≤ (6*r+5)*(6*r+5) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      omega
    rw [period,weight,show 6*(r+1)+1=6*r+7 by omega]
    calc
      _ = (period r * period r) * (6*r+7) * (6*r+7) := by ac_rfl
      _ ≤ 9*(weight r * weight r)*(6*r+1)*(6*r+7)*(6*r+7) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih)
      _ = 9*(weight r * weight r)*((6*r+1)*(6*r+7))*(6*r+7) := by ac_rfl
      _ ≤ 9*(weight r * weight r)*((6*r+5)*(6*r+5))*(6*r+7) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ = _ := by ac_rfl

def cutoff (B : Nat) := 3*(B*B)+1

private theorem high_cost (B : Nat) :
    B * period (cutoff B) ≤ 6*(cutoff B) * weight (cutoff B) := by
  let r := cutoff B
  have ha : 9*(B*B) ≤ 3*r := by dsimp [r,cutoff]; omega
  have hb : 6*r+1 ≤ 12*r := by dsimp [r,cutoff]; omega
  have hw : 9*(B*B)*(6*r+1) ≤ 6*r*(6*r) := by
    apply Nat.le_trans (Nat.mul_le_mul ha hb)
    rw [Nat.mul_assoc, Nat.mul_left_comm r 12, ← Nat.mul_assoc 3 12,
        Nat.mul_assoc 6, Nat.mul_left_comm r 6, ← Nat.mul_assoc 6 6]
    exact Nat.le_refl _
  have hs : B*period r * (B*period r) ≤ (6*r*weight r) * (6*r*weight r) := by
    calc
      _ = B*B * (period r * period r) := by ac_rfl
      _ ≤ B*B * (9*(weight r * weight r)*(6*r+1)) :=
        Nat.mul_le_mul_left _ (sq_filter r)
      _ = 9*(B*B)*(6*r+1) * (weight r * weight r) := by ac_rfl
      _ ≤ 6*r*(6*r) * (weight r * weight r) := Nat.mul_le_mul_right _ hw
      _ = _ := by ac_rfl
  change B*period r ≤ 6*r*weight r
  by_cases e : 6*r*weight r < B*period r
  · have h1 := Nat.mul_lt_mul_of_pos_left e (show 0<B*period r by omega)
    have h2 := Nat.mul_le_mul_right (6*r*weight r) (Nat.le_of_lt e)
    omega
  · omega

def toll (r v : Nat) : Nat := 6*r*hit r v

def expense (r v : Nat) : Nat := acc (toll r) v

private theorem block_expense (B a : Nat) :
    expense (cutoff B) a + B * period (cutoff B) ≤
      expense (cutoff B) (a + period (cutoff B)) := by
  unfold expense
  rw [acc_cut]
  apply Nat.add_le_add_left
  apply Nat.le_trans (high_cost B)
  unfold toll
  rw [acc_mul]
  exact Nat.mul_le_mul_left _ (survivors _ _)

private theorem more_expense (r : Nat) {a b : Nat} (h : a ≤ b) :
    expense r a ≤ expense r b := by
  unfold expense
  conv => rhs; arg 2; rw [show b=a+(b-a) by omega]
  rw [acc_cut]
  omega

private theorem long_segment (B a t : Nat) :
    expense (cutoff B) a + B*t ≤ expense (cutoff B) (a+t) + B * period (cutoff B) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < period (cutoff B)
    · exact Nat.add_le_add (more_expense _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    · let u := t - period (cutoff B)
      have hp := periods_pos (cutoff B)
      have hh := ih u (by dsimp [u]; omega)
      have hz := block_expense B (a+u)
      have ht : t = u+period (cutoff B) := by dsimp [u]; omega
      rw [ht, Nat.mul_add, ← Nat.add_assoc a]
      omega

private theorem avoid {r p v : Nat} (h : Good r v)
    (hp : IsPrime p) (a : p%3=1) (b : p%2=1) (hd : p ∣ v*v-4) :
    6*r+1 < p := by
  by_cases hc : p ≤ 6*r+1
  · have h2 := h.1
    have hh := Nat.mul_le_mul_right v (show 2≤v by omega)
    rw [show v*v-4 = (v-2)*(v+2) by
           rw [Nat.sub_mul,Nat.mul_add,Nat.mul_add, Nat.mul_comm v 2]
           omega] at hd
    obtain ⟨hl,hr⟩ := h.2 p hp a b hc
    rcases factor hp hd with e | e
    · exact False.elim (hl e)
    · exact False.elim (hr e)
  · omega

private theorem covers (r : Nat) {n j K : Nat} (hu : Units n j K)
    (he : 1 < jump n (j+K)) (hr : height n j < height n (j+K+1)) :
    toll r (height n j) ≤ jump n (j+K)-1 ∨
    (fuel n (j+K+1) = 0 ∨ 1 < jump n (j+K+1)) := by
  by_cases hv : Good r (height n j)
  · by_cases ha : (K+1)%3 = 1
    · left
      obtain ⟨hd,hp,hm⟩ := rising_prime hu he hr
      have ho := (event_data he).2.2.1
      rw [hd] at ho
      have := avoid hv hp ha ho hm
      rw [toll, hit, if_pos hv, Nat.mul_one, hd]
      omega
    · exact Or.inr (rise_then_three_mod hu he hr hv.1 ha)
  · exact Or.inl (by simp [toll,hit,hv])

private def Covered (r n j : Nat) : Prop :=
  expense r (height n j) ≤ expense r (height n 0) + loss n j ∨
   (expense r (height n j-1) ≤ expense r (height n 0) + loss n j ∧
     (fuel n j = 0 ∨ 1 < jump n j))

private theorem covered_phase {r n j K : Nat} (hp : Covered r n j)
    (hu : Units n j K) (he : 1 < jump n (j+K)) : Covered r n (j+K+1) := by
  obtain ⟨hb, hb'⟩ := phase_balance hu he
  have hw : loss n (j+K+1) = loss n j + (jump n (j+K)-1) := by
    rw [loss, units_loss hu]
  rcases hp with hp | ⟨hp, hstop⟩
  · by_cases hr : height n j < height n (j+K+1)
    · have hstep : height n (j+K+1) = height n j + 1 := by omega
      rcases covers r hu he hr with hf | hf
      · left
        rw [hstep, show expense r (height n j+1) =
            expense r (height n j) + toll r (height n j) from rfl]
        omega
      · right
        refine ⟨?_, hf⟩
        rw [hstep, Nat.add_sub_cancel]
        omega
    · have hm := more_expense r (Nat.le_of_not_gt hr)
      exact Or.inl (by omega)
  · obtain ⟨hpos, _, ho, _⟩ := event_data he
    have hz : K = 0 := by
      rcases hstop with hstop | hstop
      · rw [units_fuel hu K (by omega), hstop] at hpos
        omega
      · by_cases hh : K = 0
        · exact hh
        · have e := hu 0 (by omega)
          simp at e
          omega
    have hm := more_expense r (show height n (j+K+1) ≤ height n j - 1 from by omega)
    exact Or.inl (by omega)

private theorem covered_prefix (r n b : Nat) :
    ∃ j K, j+K=b ∧ Units n j K ∧ Covered r n j ∧
      fuel n j + j + loss n j = n*n-1 := by
  induction b with
  | zero =>
    exact ⟨0, 0, rfl, fun _ h => by omega, Or.inl (Nat.le_refl _), rfl⟩
  | succ b ih =>
    obtain ⟨j,K,hb,hu,hp,hf⟩ := ih
    by_cases he : jump n (j+K) = 1
    · refine ⟨j,K+1,by omega,?_,hp,hf⟩
      intro q hq
      by_cases h : q=K
      · rwa [h]
      · exact hu q (by omega)
    · have h1 := jump_positive n (j+K)
      have hd : 1 < jump n (j+K) := by omega
      refine ⟨j+K+1, 0, by omega, fun _ h => by omega, covered_phase hp hu hd, ?_⟩
      obtain ⟨hpos,hfit,_⟩ := event_data hd
      rw [units_fuel hu K (by omega)] at hpos hfit
      rw [advance, units_fuel hu K (by omega), loss, units_loss hu]
      omega

private theorem bound {B n j : Nat} (hp : Covered (cutoff B) n j)
    (hf : fuel n j + j + loss n j = n*n-1) :
    B*j ≤ (B+1)*loss n j + B*(period (cutoff B)+1) := by
  have hh : height n j + loss n j = height n 0 + j := by
    unfold height centre
    rw [show fuel n 0=n*n-1 from rfl]
    omega
  have he : expense (cutoff B) (height n j-1) ≤
            expense (cutoff B) (height n 0) + loss n j := by
    rcases hp with hp | ⟨hp,_⟩
    · exact Nat.le_trans (more_expense _ (by omega)) hp
    · exact hp
  let t := height n j-1-height n 0
  have hw : B*t ≤ loss n j + B*period (cutoff B) := by
    by_cases h : height n 0 ≤ height n j-1
    · have hl := long_segment B (height n 0) t
      rw [show height n 0+t=height n j-1 by dsimp [t]; omega] at hl
      omega
    · rw [show t=0 by dsimp [t]; omega, Nat.mul_zero]
      exact Nat.zero_le _
  have hx := Nat.mul_le_mul_left B (show j≤loss n j+t+1 by dsimp [t]; omega)
  rw [Nat.mul_add,Nat.mul_add, Nat.mul_one] at hx
  rw [Nat.succ_mul, Nat.mul_add, Nat.mul_one]
  omega

/-- A uniform bound for the last jump before any cutoff b. -/
theorem prefix_bound (B n b : Nat) :
    ∃ j K, j+K=b ∧ Units n j K ∧
      fuel n j + j + loss n b = n*n-1 ∧
      B*j ≤ (B+1)*loss n b + B*(period (cutoff B)+1) := by
  obtain ⟨j,K,hb,hu,hp,hf⟩ := covered_prefix (cutoff B) n b
  rw [← hb, units_loss hu]
  exact ⟨j,K,rfl,hu,hf,bound hp hf⟩

/-- A finite consequence for arbitrary B > 0. -/
theorem finite_pair {n B : Nat} (hn : 2 ≤ n) (hb : 0 < B)
    (hl : (2*B+1)*totalLoss n + B*(n+period (cutoff B)+2) ≤ B*(n*n)) :
    ∃ p : Nat, n < p ∧ IsPrime p ∧ IsPrime (p+2) := by
  obtain ⟨j,K,hk,hu,hf,hj⟩ := prefix_bound B n (n*n)
  change fuel n j + j + totalLoss n = n*n-1 at hf
  change B*j ≤ (B+1)*totalLoss n + B*(period (cutoff B)+1) at hj
  apply prime_pair_of_tail (j:=j) hn
  · intro i hi
    by_cases h : i < n*n
    · have hq := hu (i-j) (by omega)
      rwa [show j+(i-j)=i by omega] at hq
    · have hx := fuel_upper n i
      have hh : fuel n i = 0 := by omega
      simp [jump,takeStep,hh]
  · have hsq := Nat.mul_le_mul hn hn
    have hh := congrArg (fun z => B*z)
      (show fuel n j+j+totalLoss n+1=n*n by omega)
    dsimp only at hh
    rw [Nat.add_mul (2*B), Nat.one_mul, Nat.mul_assoc 2 B] at hl
    rw [Nat.add_mul B 1,Nat.one_mul] at hj
    simp only [Nat.mul_add,Nat.mul_one] at hh hj hl
    have h2 : B*2 = B+B := by omega
    apply Nat.le_of_mul_le_mul_left _ hb
    omega

theorem pair_below_half {n B : Nat} (hb : 0 < B)
    (hn : 4*B+4 ≤ n) (ht : period (cutoff B)+2 ≤ n)
    (hl : (2*B+2)*totalLoss n ≤ B*(n*n)) :
    ∃ p : Nat, n < p ∧ IsPrime p ∧ IsPrime (p+2) := by
  have hw : (2*B+2)*(n+period (cutoff B)+2) ≤ n*n := by
    calc
      _ ≤ (2*B+2)*(2*n) := Nat.mul_le_mul_left _ (by omega)
      _ = (4*B+4)*n := by rw [← Nat.mul_assoc,show (2*B+2)*2=4*B+4 by omega]
      _ ≤ n*n := Nat.mul_le_mul_right _ hn
  apply finite_pair (B:=B) (by omega) hb
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*B+2 by omega)
  rw [Nat.mul_add (2*B+2)]
  calc
    _ = (2*B+1)*((2*B+2)*totalLoss n) +
        B*((2*B+2)*(n+period (cutoff B)+2)) := by ac_rfl
    _ ≤ (2*B+1)*(B*(n*n)) + B*(n*n) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul_left _ hw)
    _ = _ := by rw [show 2*B+2=2*B+1+1 by omega, Nat.succ_mul (2*B+1)]

end
end Filtered

/-- An equivalent formulation of liminf Δ(n)/n² < 1/2 without real numbers.
    We choose B once, independently of b and n. -/
def BelowHalf : Prop :=
  ∃ B : Nat, 0 < B ∧ ∀ b : Nat, ∃ n : Nat, b < n ∧
    (2*B+2)*totalLoss n ≤ B*(n*n)

theorem twins_of_below_half (h : BelowHalf) : InfinitelyManyTwins := by
  obtain ⟨B,hB,h⟩ := h
  intro b
  obtain ⟨n,hb,hl⟩ := h (b+4*B+4+Filtered.period (Filtered.cutoff B)+2)
  obtain ⟨p,hp,h1,h2⟩ := Filtered.pair_below_half hB (by omega) (by omega) hl
  exact ⟨p, by omega, h1, h2⟩

#print axioms Filtered.prefix_bound
#print axioms Filtered.finite_pair
#print axioms twins_of_below_half
end TwinReduction

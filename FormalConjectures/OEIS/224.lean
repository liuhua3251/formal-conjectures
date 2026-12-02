/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Number of squares $\bmod n$

The number of squares modulo $n$.
This is the cardinality of the set $\{k^2 \bmod n \mid k \in \{0, 1, \dots, n-1\}\}$.

*References:*
- [A000224](https://oeis.org/A000224)
-/

@[expose] public section

namespace OeisA224

/-- The number of squares modulo $n$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    Finset.card ((Finset.range n).image (fun k : ℕ => k ^ 2 % n))

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide

/--
$n^2 \equiv 1 \pmod{a(n)(a(n)-1)}$ if and only if $n$ is an odd prime.
- Thomas Ordowski, Apr 13 2025
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 1 < n) :
    (n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)] := by
  sorry

open Finset

/-- For $n \ne 0$, $a(n)$ is the number of squares in `ZMod n`. -/
@[category API, AMS 11]
theorem a_eq_card_image_sq (n : ℕ) [NeZero n] :
    a n = #(univ.image fun x : ZMod n ↦ x ^ 2) := by
  rw [a, if_neg (NeZero.ne n), ← card_image_of_injective _ (ZMod.val_injective n), image_image]
  congr 1
  ext r
  simp only [mem_image, mem_range, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, by rw [← Nat.cast_pow, ZMod.val_natCast]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, ZMod.val_lt x, by
      rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]⟩

/-- The sequence is multiplicative, by the Chinese remainder theorem. -/
@[category API, AMS 11]
theorem a_mul {m n : ℕ} (h : m.Coprime n) : a (m * n) = a m * a n := by
  rcases m.eq_zero_or_pos with rfl | hm
  · obtain rfl := (Nat.coprime_zero_left n).mp h
    decide
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain rfl := (Nat.coprime_zero_right m).mp h
    decide
  have := NeZero.of_pos hm
  have := NeZero.of_pos hn
  have := NeZero.of_pos (Nat.mul_pos hm hn)
  let e := ZMod.chineseRemainder h
  rw [a_eq_card_image_sq, a_eq_card_image_sq, a_eq_card_image_sq, ← card_product,
    ← card_image_of_injective _ e.injective, image_image]
  have he : (e ∘ fun x ↦ x ^ 2) = (fun y ↦ y ^ 2) ∘ e := funext fun x ↦ map_pow e x 2
  rw [he, ← image_image, image_univ_of_surjective e.surjective]
  congr 1
  ext ⟨x, y⟩
  simp [Prod.pow_mk]

/-- For an odd prime $p$, $a(p) = (p + 1) / 2$: the squares modulo $p$ are $0$ and the
$(p - 1) / 2$ quadratic residues. -/
@[category API, AMS 11]
theorem a_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : a p = (p + 1) / 2 := by
  sorry

/-- For an odd prime $p$ and every $k$, $a(p^k) = \lfloor p^{k+1} / (2p + 2) \rfloor + 1$
(David W. Wilson, OEIS A000224). -/
@[category API, AMS 11]
theorem a_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    a (p ^ k) = p ^ (k + 1) / (2 * p + 2) + 1 := by
  sorry

/-- For $k \ge 1$, $a(2^k) = \lfloor 2^k / 6 \rfloor + 2$ (David W. Wilson, OEIS A000224). -/
@[category API, AMS 11]
theorem a_two_pow {k : ℕ} (hk : k ≠ 0) : a (2 ^ k) = 2 ^ k / 6 + 2 := by
  sorry

/-- If $p$ is an odd prime, then $p^2 \equiv 1 \pmod{a(p)(a(p)-1)}$, since
$a(p)(a(p)-1) = (p^2 - 1) / 4$. This is the forward implication of the conjecture. -/
@[category research solved, AMS 11]
theorem conjecture.variants.odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ^ 2 ≡ 1 [MOD a p * (a p - 1)] := by
  sorry

/-- The conjecture holds for every even $n$: both sides are false, since $n^2$ and
$a(n)(a(n)-1)$ are even. -/
@[category research solved, AMS 11]
theorem conjecture.variants.even {n : ℕ} (hn : Even n) :
    (n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)] := by
  refine iff_of_false (fun h ↦ h.2 (h.1.even_iff.mp hn)) fun h ↦ ?_
  have h2 := Nat.ModEq.of_dvd (even_iff_two_dvd.mp (Nat.even_mul_pred_self (a n))) h
  have : n ^ 2 % 2 = 0 := Nat.even_iff.mp ((Nat.even_pow' two_ne_zero).mpr hn)
  rw [Nat.ModEq, this] at h2
  omega

/-- The conjecture holds for every prime power $n = p^k$ with $k \ge 1$. -/
@[category research solved, AMS 11]
theorem conjecture.variants.prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((p ^ k).Prime ∧ p ^ k ≠ 2) ↔ (p ^ k) ^ 2 ≡ 1 [MOD a (p ^ k) * (a (p ^ k) - 1)] := by
  sorry

/-- The conjecture holds for every product $n = pq$ of two distinct primes. -/
@[category research solved, AMS 11]
theorem conjecture.variants.prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    ((p * q).Prime ∧ p * q ≠ 2) ↔ (p * q) ^ 2 ≡ 1 [MOD a (p * q) * (a (p * q) - 1)] := by
  sorry

end OeisA224

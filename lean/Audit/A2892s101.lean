import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s101

def r0 : Fin 26 → ℤ := Pi.single 0 1
def r1 : Fin 26 → ℤ := Pi.single 1 1
def r2 : Fin 26 → ℤ := Pi.single 2 1
def br2 : Fin 26 → ℤ := Pi.single 3 1
def r3 : Fin 26 → ℤ := Pi.single 4 1
def br3 : Fin 26 → ℤ := Pi.single 5 1
def r4 : Fin 26 → ℤ := Pi.single 6 1
def r5 : Fin 26 → ℤ := Pi.single 7 1
def r6 : Fin 26 → ℤ := Pi.single 8 1
def r7 : Fin 26 → ℤ := Pi.single 9 1
def br7 : Fin 26 → ℤ := Pi.single 10 1
def r8 : Fin 26 → ℤ := Pi.single 11 1
def br8 : Fin 26 → ℤ := Pi.single 12 1
def r9 : Fin 26 → ℤ := Pi.single 13 1
def r10 : Fin 26 → ℤ := Pi.single 14 1
def br10 : Fin 26 → ℤ := Pi.single 15 1
def r11 : Fin 26 → ℤ := Pi.single 16 1
def r12 : Fin 26 → ℤ := Pi.single 17 1
def r13 : Fin 26 → ℤ := Pi.single 18 1
def r14 : Fin 26 → ℤ := Pi.single 19 1
def r15 : Fin 26 → ℤ := Pi.single 20 1
def r16 : Fin 26 → ℤ := Pi.single 21 1
def r17 : Fin 26 → ℤ := Pi.single 22 1
def r18 : Fin 26 → ℤ := Pi.single 23 1
def r19 : Fin 26 → ℤ := Pi.single 24 1
def r20 : Fin 26 → ℤ := Pi.single 25 1

def ts1 : Fin 26 → ℤ := r0 + r1
def s1 : Fin 26 → ℤ := r1 + r5
def s2 : Fin 26 → ℤ := r0 + 2 • r1 + r4
def s3 : Fin 26 → ℤ := r12
def ts3 : Fin 26 → ℤ := 2 • r0 + 3 • r1 + 2 • r4 + r5 + r6 + r11
def ts4 : Fin 26 → ℤ := 2 • r1 + 2 • r4 + 2 • r5 + r16
def s5 : Fin 26 → ℤ := r7 + br7 + r12 + r18
def ts5 : Fin 26 → ℤ := r7 + br7 + 2 • r12 + r16 + 2 • r18 + 2 • r20
def s6 : Fin 26 → ℤ := 5 • r4 + 2 • r5 + 3 • r6 + r9 + 2 • r11 + r15 + 2 • r16 + 5 • r1 + 3 • r0
def s7 : Fin 26 → ℤ := r1 + 3 • r4 + r5 + r6 + r9 + r11 + r13 + r15 + 2 • r16 + r17 + r19
def ts6 : Fin 26 → ℤ := 2 • r0 + 3 • r1 + 2 • r4 + r5 + 2 • r6 + r7 + br7 + r8 + br8 + 2 • r9 + 2 • r10 + 2 • br10 + 4 • r11 + 3 • r12 + 3 • r13 + 4 • r14 + 5 • r15 + 7 • r16 + 7 • r17 + 7 • r18 + 7 • r19 + 12 • r20
def s8 : Fin 26 → ℤ := r0 + 4 • r1 + 4 • r4 + 5 • r5 + 2 • r6 + 3 • r11 + r12 + r14 + r15 + 4 • r16 + r17 + r20
def s9 : Fin 26 → ℤ := 4 • r0 + 6 • r1 + 9 • r4 + 2 • r5 + 7 • r6 + 3 • r9 + 5 • r11 + r13 + r14 + 4 • r15 + 6 • r16 + 3 • r17 + r20
def s10 : Fin 26 → ℤ := r8 + br8 + 2 • r11 + r12 + r13 + r14 + r15 + 2 • r16 + 2 • r17 + r18 + r19 + 5 • r20
def ts8 : Fin 26 → ℤ := 2 • r4 + r5 + 2 • r6 + r8 + br8 + 2 • r9 + r10 + br10 + 4 • r11 + r12 + 3 • r13 + 3 • r14 + 5 • r15 + 7 • r16 + 7 • r17 + 5 • r18 + 7 • r19 + 12 • r20
def s11 : Fin 26 → ℤ := r2 + br2 + r4 + 3 • r6 + r8 + br8 + 3 • r9 + r10 + br10 + 2 • r11 + r12 + 4 • r13 + 3 • r14 + 6 • r15 + 5 • r16 + 7 • r17 + 7 • r18 + 10 • r19 + 11 • r20
def ts9 : Fin 26 → ℤ := 2 • r0 + 8 • r1 + 12 • r4 + 10 • r5 + 8 • r6 + 4 • r9 + 10 • r11 + 4 • r12 + 3 • r13 + 5 • r14 + 9 • r15 + 17 • r16 + 7 • r17 + 3 • r18 + 3 • r19 + 10 • r20
def s12 : Fin 26 → ℤ := r6 + 2 • r7 + 2 • br7 + r8 + br8 + r9 + 2 • r10 + 2 • br10 + r11 + 3 • r12 + 2 • r13 + 3 • r14 + 4 • r15 + 4 • r16 + 5 • r17 + 11 • r18 + 8 • r19 + 15 • r20
def s13 : Fin 26 → ℤ := 3 • r0 + 9 • r1 + 13 • r4 + 9 • r5 + 10 • r6 + 6 • r9 + 14 • r11 + 3 • r12 + 4 • r13 + 7 • r14 + 11 • r15 + 18 • r16 + 10 • r17 + 3 • r18 + 5 • r19 + 11 • r20
def s14 : Fin 26 → ℤ := r5 + 4 • r7 + 4 • br7 + 2 • r8 + 2 • br8 + 2 • r9 + 2 • r10 + 2 • br10 + r11 + 9 • r12 + 4 • r13 + 3 • r14 + 5 • r15 + 6 • r16 + 7 • r17 + 15 • r18 + 10 • r19 + 21 • r20
def s17 : Fin 26 → ℤ := r1 + 3 • r3 + 3 • br3 + 2 • r4 + r5 + 5 • r6 + 2 • r7 + br7 + r8 + br8 + 3 • r9 + r10 + br10 + 8 • r11 + 2 • r12 + 4 • r13 + 8 • r14 + 13 • r15 + 14 • r16 + 19 • r17 + 10 • r18 + 12 • r19 + 29 • r20
def ts12 : Fin 26 → ℤ := r2 + br2 + 2 • r6 + 2 • r7 + 2 • br7 + 5 • r8 + 5 • br8 + 2 • r9 + 5 • r10 + 5 • br10 + 2 • r11 + 6 • r12 + 7 • r13 + 9 • r14 + 9 • r15 + 7 • r16 + 13 • r17 + 21 • r18 + 21 • r19 + 34 • r20
def s18 : Fin 26 → ℤ := r3 + br3 + 3 • r4 + 4 • r6 + 2 • r7 + 2 • br7 + 2 • r8 + 2 • br8 + 8 • r9 + 2 • r10 + 2 • br10 + 9 • r11 + 3 • r12 + 9 • r13 + 9 • r14 + 15 • r15 + 15 • r16 + 24 • r17 + 14 • r18 + 20 • r19 + 31 • r20

def claim_1 : Prop :=
  br7 = s17 + s14 + 41 • s13 + 39 • s12 + 25 • ts9 + 12 • s11 + 23 • ts8 + 39 • s10 + 27 • s9 + 2 • s5 + 307 • ts4 + 40 • ts3 + 181 • s3 + 343 • ts1 - 28 • s18 - 12 • ts12 - 41 • ts9 - 47 • ts6 - 52 • s8 - 31 • ts5 - 61 • s7 - 49 • s6 - 278 • s2 - 155 • s1 - 85 • r0

end Audit.A2892s101

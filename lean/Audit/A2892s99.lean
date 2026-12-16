import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s99

def B (i : Fin 26) (c : ℤ) : Fin 26 → ℤ := Pi.single i c
def rho0v : Fin 26 → ℤ := B 0 1
def rho6v : Fin 26 → ℤ := B 8 1
def sigma1v : Fin 26 → ℤ := B 1 1 + B 7 1
def sigma2v : Fin 26 → ℤ := B 0 1 + B 1 2 + B 6 1
def sigma3v : Fin 26 → ℤ := B 17 1
def sigma5v : Fin 26 → ℤ := B 0 3 + B 1 5 + B 6 5 + B 7 2 + B 8 3 + B 13 1 + B 16 2 + B 20 1 + B 21 2
def sigma6v : Fin 26 → ℤ := B 1 1 + B 6 3 + B 7 1 + B 8 1 + B 13 1 + B 16 1 + B 18 1 + B 20 1 + B 21 2 + B 22 1 + B 24 1
def sigma7v : Fin 26 → ℤ := B 6 1 + B 7 2 + B 17 2 + B 21 2 + B 23 1 + B 25 2
def sigma8v : Fin 26 → ℤ := B 0 1 + B 1 4 + B 6 4 + B 7 5 + B 8 2 + B 16 3 + B 17 1 + B 19 1 + B 20 1 + B 21 4 + B 22 1 + B 25 2
def sigma9v : Fin 26 → ℤ := B 0 4 + B 1 6 + B 6 9 + B 7 2 + B 8 7 + B 13 3 + B 16 5 + B 18 1 + B 19 1 + B 20 4 + B 21 6 + B 22 3 + B 25 1
def sigma10v : Fin 26 → ℤ := B 11 1 + B 12 1 + B 16 2 + B 17 1 + B 18 1 + B 19 1 + B 20 1 + B 21 2 + B 22 1 + B 23 1 + B 24 1 + B 25 5
def sigma11v : Fin 26 → ℤ := B 2 1 + B 3 1 + B 6 1 + B 8 3 + B 11 1 + B 12 1 + B 13 3 + B 14 1 + B 15 1 + B 16 2 + B 17 1 + B 18 4 + B 19 3 + B 20 6 + B 21 5 + B 22 7 + B 23 7 + B 24 10 + B 25 11
def sigma12v : Fin 26 → ℤ := B 8 1 + B 9 2 + B 10 2 + B 11 1 + B 12 1 + B 13 1 + B 14 2 + B 15 2 + B 16 1 + B 17 3 + B 18 2 + B 19 3 + B 20 4 + B 21 6 + B 22 5 + B 23 11 + B 24 8 + B 25 15
def sigma13v : Fin 26 → ℤ := B 0 3 + B 1 9 + B 6 13 + B 7 9 + B 8 10 + B 13 6 + B 16 14 + B 17 3 + B 18 4 + B 19 7 + B 20 11 + B 21 18 + B 22 10 + B 23 3 + B 24 5 + B 25 11
def sigma14v : Fin 26 → ℤ := B 7 1 + B 9 4 + B 10 4 + B 11 2 + B 12 2 + B 13 2 + B 14 2 + B 15 2 + B 16 1 + B 17 9 + B 18 4 + B 19 3 + B 20 5 + B 21 6 + B 22 7 + B 23 15 + B 24 10 + B 25 21
def sigma18v : Fin 26 → ℤ := B 4 1 + B 5 1 + B 6 3 + B 8 4 + B 9 1 + B 10 1 + B 11 2 + B 12 2 + B 13 8 + B 14 2 + B 15 2 + B 16 9 + B 17 3 + B 18 9 + B 19 9 + B 20 15 + B 21 15 + B 22 24 + B 23 14 + B 24 20 + B 25 31
def tsigma1v : Fin 26 → ℤ := B 0 1 + B 1 1
def tsigma3v : Fin 26 → ℤ := B 0 2 + B 1 3 + B 6 2 + B 7 1 + B 8 1 + B 16 1
def tsigma4v : Fin 26 → ℤ := B 1 2 + B 6 2 + B 7 2 + B 21 1
def tsigma5v : Fin 26 → ℤ := B 9 1 + B 10 1 + B 17 2 + B 21 1 + B 23 2 + B 25 2
def tsigma6v : Fin 26 → ℤ := B 0 4 + B 1 9 + B 6 10 + B 7 5 + B 8 7 + B 13 2 + B 16 7 + B 19 2 + B 20 4 + B 21 8 + B 22 2 + B 25 2
def tsigma8v : Fin 26 → ℤ := B 6 2 + B 7 1 + B 8 2 + B 11 1 + B 12 1 + B 13 2 + B 14 1 + B 15 1 + B 16 4 + B 17 1 + B 18 3 + B 19 3 + B 20 5 + B 21 7 + B 22 7 + B 23 5 + B 24 7 + B 25 12
def tsigma9v : Fin 26 → ℤ := B 0 2 + B 1 8 + B 6 12 + B 7 10 + B 8 8 + B 13 4 + B 16 10 + B 17 4 + B 18 3 + B 19 5 + B 20 9 + B 21 17 + B 22 7 + B 23 3 + B 24 3 + B 25 10
def tsigma10v : Fin 26 → ℤ := B 0 1 + B 1 4 + B 4 1 + B 5 1 + B 6 8 + B 7 5 + B 8 7 + B 13 4 + B 16 9 + B 17 2 + B 18 3 + B 19 5 + B 20 9 + B 21 14 + B 22 11 + B 23 3 + B 24 5 + B 25 12
def tsigma12v : Fin 26 → ℤ := B 2 1 + B 3 1 + B 8 2 + B 9 2 + B 10 2 + B 11 5 + B 12 5 + B 13 2 + B 14 5 + B 15 5 + B 16 2 + B 17 6 + B 18 7 + B 19 9 + B 20 9 + B 21 7 + B 22 13 + B 23 21 + B 24 21 + B 25 34
def claim_1 : Prop := rho6v = 8 • sigma14v + 14 • sigma13v + 11 • tsigma10v + 7 • sigma12v + 4 • sigma11v + 6 • tsigma8v + 7 • sigma10v + 8 • sigma9v + 89 • tsigma4v + 14 • tsigma3v + 32 • sigma3v + 121 • tsigma1v - 10 • sigma18v - 4 • tsigma12v - 15 • tsigma9v - 15 • tsigma6v - 12 • sigma8v - 28 • tsigma5v - 12 • sigma7v - 21 • sigma6v - 81 • sigma2v - 73 • sigma1v - 51 • rho0v

end Audit.A2892s99

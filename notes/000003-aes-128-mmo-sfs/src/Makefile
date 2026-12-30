CC      ?= cc
CFLAGS  ?= -std=c11 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -O3
LDFLAGS ?= -pthread
NATIVE_FLAGS := -march=native

TARGETS := verify_witness verify_theory aes7r_mmo_solver trail_finder

.PHONY: all test compare-modes bench clean

all: $(TARGETS)

verify_witness: verify_witness.c
	$(CC) $(CFLAGS) $< -o $@

verify_theory: verify_theory.c top_trails.h
	$(CC) $(CFLAGS) $< -lm -o $@

aes7r_mmo_solver: aes7r_mmo_solver.c top_trails.h
	$(CC) $(CFLAGS) $(NATIVE_FLAGS) $(LDFLAGS) $< -lm -o $@

trail_finder: trail_finder.c
	$(CC) $(CFLAGS) $(NATIVE_FLAGS) $(LDFLAGS) $< -lm -o $@

test: verify_witness verify_theory aes7r_mmo_solver
	./verify_witness
	./verify_theory
	./aes7r_mmo_solver --test-witness

compare-modes: aes7r_mmo_solver
	./aes7r_mmo_solver --compare-modes 8 0

bench: aes7r_mmo_solver
	./aes7r_mmo_solver --bench top_trails.h 9 8 5000000

clean:
	rm -f $(TARGETS) *.o

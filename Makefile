# Reproducible build and verification Makefile for Double Sine-Gordon Half-Harmonic Resonance

SHELL   := /bin/bash
CC      := gcc
PYTHON  := python3
CFLAGS  := -std=c99 -Wall -Wextra -Werror -ffp-contract=off -frounding-math \
           -fno-math-errno -fno-trapping-math -mno-fma -mno-80387 -fno-builtin

OUT_DIR := code/build_verify
BIN_O0  := $(OUT_DIR)/cert_O0
BIN_O2  := $(OUT_DIR)/cert_O2
BIN_UB  := $(OUT_DIR)/cert_ubsan

.PHONY: all build audit parity sabotage cert mpmath lean figures check-sums clean

all: build audit parity sabotage mpmath lean

build: $(BIN_O0) $(BIN_O2) $(BIN_UB)

$(OUT_DIR):
	mkdir -p $(OUT_DIR)

$(BIN_O0): code/cert_dsg_half_harmonic.c | $(OUT_DIR)
	$(CC) $(CFLAGS) -O0 -o $@ code/cert_dsg_half_harmonic.c

$(BIN_O2): code/cert_dsg_half_harmonic.c | $(OUT_DIR)
	$(CC) $(CFLAGS) -O2 -o $@ code/cert_dsg_half_harmonic.c

$(BIN_UB): code/cert_dsg_half_harmonic.c | $(OUT_DIR)
	$(CC) $(CFLAGS) -O1 -fsanitize=undefined,address -fno-sanitize-recover=all -o $@ code/cert_dsg_half_harmonic.c

audit: build
	@set -euo pipefail; \
	for b in $(BIN_O0) $(BIN_O2) $(BIN_UB); do \
	  dis_f="$(OUT_DIR)/$$(basename "$$b").audit.dis"; \
	  elf_f="$(OUT_DIR)/$$(basename "$$b").audit.elf"; \
	  nm_f="$(OUT_DIR)/$$(basename "$$b").audit.nm"; \
	  objdump -d --no-show-raw-insn "$$b" > "$$dis_f"; \
	  readelf -d "$$b" > "$$elf_f"; \
	  nm -u "$$b" > "$$nm_f"; \
	  fma=$$(awk -F'\t' 'NF>=2 {print $$2}' "$$dis_f" | awk '/^(vf(n?m)(add|sub))/{c++} END{print c+0}'); \
	  hws=$$(awk -F'\t' 'NF>=2 {print $$2}' "$$dis_f" | awk '/^(v?sqrt[sp][sd]|fsqrt)([ \t]|$$)/{c++} END{print c+0}'); \
	  x87=$$(awk -F'\t' 'NF>=2 {print $$2}' "$$dis_f" | awk '/^(f(ld|st|add|sub|mul|div|ild|ist)[a-z0-9]*|fsin|fcos|fsincos|fptan|fpatan|fyl2x|fyl2xp1|f2xm1)([ \t]|$$)/{c++} END{print c+0}'); \
	  libm=$$(awk '/libm/{c++} END{print c+0}' "$$elf_f"); \
	  bad_sym=$$(awk '{print $$NF}' "$$nm_f" | sed 's/@.*//' | awk '!/^(__|_|(printf|fprintf|sprintf|snprintf|puts|putchar|fwrite|fflush|strcmp|strncmp|strlen|atoi|strtol|exit|abort|malloc|free|calloc|realloc|memcpy|memset|memmove)$$)/ {print}'); \
	  m=0; \
	  if [ -n "$$bad_sym" ]; then m=$$(printf '%s\n' "$$bad_sym" | wc -l); echo "$$b: unexpected external symbols: $$bad_sym" >&2; fi; \
	  echo "$$b: FMA=$$fma hwsqrt=$$hws x87=$$x87 libm_needed=$$libm bad_math_sym=$$m"; \
	  test "$$fma" -eq 0; \
	  test "$$hws" -eq 0; \
	  test "$$x87" -eq 0; \
	  test "$$libm" -eq 0; \
	  test "$$m" -eq 0; \
	done

parity: build
	@set -e; \
	./$(BIN_O0) > $(OUT_DIR)/cert_O0.txt; \
	./$(BIN_O2) > $(OUT_DIR)/cert_O2.txt; \
	./$(BIN_UB) > $(OUT_DIR)/cert_ubsan.txt; \
	sha_o0=$$(sha256sum $(OUT_DIR)/cert_O0.txt | awk '{print $$1}'); \
	sha_o2=$$(sha256sum $(OUT_DIR)/cert_O2.txt | awk '{print $$1}'); \
	sha_ub=$$(sha256sum $(OUT_DIR)/cert_ubsan.txt | awk '{print $$1}'); \
	test "$$sha_o0" = "$$sha_o2"; \
	test "$$sha_o2" = "$$sha_ub"; \
	echo "PARITY: BYTE_IDENTICAL (-O0 == -O2 == UBSan, SHA-256 $$sha_o2)"

sabotage: $(BIN_O2)
	./$(BIN_O2) --only-sabotage

cert: $(BIN_O2)
	./$(BIN_O2)

mpmath:
	$(PYTHON) -B code/check_mpmath.py

lean:
	@set -e; \
	cd lean && lake build && lake env leanchecker DsgHalfHarmonic && lake env lean AxiomsCheck.lean

figures:
	$(PYTHON) figures/make_figures.py

check-sums:
	sha256sum -c results/SHA256SUMS

clean:
	rm -rf $(OUT_DIR)

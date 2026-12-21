# Each talk is a folder with its entry point, `slides.typ`

TALKS := arithmetization riscv

# The fonts
ifeq ($(shell uname -s),Darwin)
TEXT_FONT ?= Avenir Next
CODE_FONT ?= Menlo
else
TEXT_FONT ?= DejaVu Sans
CODE_FONT ?= DejaVu Sans Mono
endif

TYPST_FLAGS := --root . --input "text-font=$(TEXT_FONT)" --input "code-font=$(CODE_FONT)"

.PHONY: all clean $(TALKS)

all: $(TALKS)

$(TALKS): %: %/slides.pdf

# Compile slides for each talk
%/slides.pdf: %/*.typ template.typ
	typst compile $(TYPST_FLAGS) $*/slides.typ $@

# Recompile one talk on every save: `make watch-riscv`
watch-%:
	typst watch $(TYPST_FLAGS) $*/slides.typ $*/slides.pdf

# Clean up generated slides
clean:
	rm -f $(addsuffix /slides.pdf,$(TALKS))

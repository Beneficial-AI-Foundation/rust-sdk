"""Inputs of the differential check of the `Authority` model: lines `category hex(UTF-8 bytes)`.

Deterministic: the exhaustive categories enumerate, the others use `random.Random(20261217)`."""
import itertools
import random
import sys

rng = random.Random(20261217)
out = sys.stdout


def put(cat, text):
    out.write(f"{cat} {text.encode('utf-8').hex()}\n")


# Every string of length 0 to 6 over eight characters, one of each role in the grammar.
for n in range(7):
    for t in itertools.product("a1:@[]%/", repeat=n):
        put("exhaustive", "".join(t))
# Every char below U+0800 alone, as a prefix, inside and as a suffix of a short name.
for c in range(0x800):
    for t in (chr(c), chr(c) + "a", "a" + chr(c) + "b", "a" + chr(c)):
        put("char", t)

# Every decimal number below 100000 after a colon.
for n in range(100000):
    put("number", f"h:{n}")

PLAIN = "abcXYZ019!$&'()*+,-.;=_~"
DIGITS = "0123456789"


def word(alphabet, low, high):
    return "".join(rng.choice(alphabet) for _ in range(rng.randint(low, high)))


def shaped():
    """A text of the shape `[userinfo@]host[:port]`."""
    user = rng.choice(["", "", "", word(PLAIN + "%:", 0, 8) + "@", word(PLAIN, 0, 4) + "@"])
    host = rng.choice([
        word(PLAIN, 0, 20),
        ".".join(word("abcxyz019-", 1, 8) for _ in range(rng.randint(1, 5))),
        ".".join(str(rng.randint(0, 299)) for _ in range(4)),
        "[" + word("0123456789abcdefABCDEF:", 0, 30) + "]",
        "[" + ":".join(word("0123456789abcdef", 0, 4) for _ in range(rng.randint(1, 10))) + "]",
        "[" + word(PLAIN + ":%", 0, 12) + "]",
    ])
    port = rng.choice(["", "", ":", ":" + word(DIGITS, 1, 6), ":" + word(DIGITS + "+-a", 1, 6)])
    return user + host + port


def mutated(text):
    """`text` with one to three characters inserted, replaced or removed."""
    chars = list(text)
    for _ in range(rng.randint(1, 3)):
        i = rng.randint(0, len(chars))
        c = rng.choice("a0:@[]%/?# .+-\\\"<>^`{|}é")
        k = rng.randint(0, 2)
        if k == 0:
            chars.insert(i, c)
        elif i < len(chars):
            chars[i:i + 1] = [c] if k == 1 else []
    return "".join(chars)


for _ in range(60000):
    put("shaped", shaped())
for _ in range(60000):
    put("mutated", mutated(shaped()))
for _ in range(60000):
    put("ascii", word([chr(c) for c in range(0x20, 0x7f)], 1, 30))
for _ in range(40000):
    put("grammar", word("a1:@[]%/?#.+", 1, 24))
for _ in range(10000):
    chars = []
    for _ in range(rng.randint(1, 10)):
        c = rng.choice([rng.randint(0, 0x7f), rng.randint(0x80, 0x7ff), rng.randint(0x800, 0xd7ff),
                        rng.randint(0xe000, 0xffff), rng.randint(0x10000, 0x10ffff)])
        chars.append(chr(c))
    put("unicode", "".join(chars))
# Long texts, far above the lengths of the other categories.
for n in (255, 256, 1000, 65534, 65535, 65536, 70000):
    for t in ("a" * n, "a" * n + ":80", "u" * n + "@h:80", "[" + "0" * n + "]"):
        put("long", t)

# Cryptographic Timestamp Proof — paper_classical-spin-big-image (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_classical-spin-big-image (v2)`
- **Proof Package Generated:** `2026-12-23 17:32:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `bb10f376d675a9d34b7793c100c436eaebcbae28f18f4c48e1462a0cbb97aa05`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 17:32:15 UTC** (signed by DigiCert, serial `0xAA12ACDAC76F75B278B61D81E13942ED`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 17:32 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `part_a_ranks_three_to_six_v2_frozen.pdf` | 617,629 | `abfe0d901f39dc55065d7f4673cf37dbbbeb3d688839ab4556135e1363b5afee` |
| `part_a_ranks_three_to_six_v2_source.zip` | 39,465 | `b03754aba9b3ba9e5bac0f4d41b504118d5ceae62c89bc5528662097a48894b5` |
| `part_b_symplectic_orthogonal_up_to_rank_six_v2_frozen.pdf` | 619,038 | `401f8039b12c29b9861c56f651fc099d3872a3df22bb4efac3b2f31a02c2738c` |
| `part_b_symplectic_orthogonal_up_to_rank_six_v2_source.zip` | 31,544 | `628e7ddafada8b450603ca62bb5ad26cdaacf7911432f0ed035e2a98cc8aca93` |
| `part_c_g2_odd_orthogonal_v2_frozen.pdf` | 549,580 | `d50bf91e9103bf8b7f045a615eb34cf2b4ddbda1cd21f385b76ec34005f8c7c3` |
| `part_c_g2_odd_orthogonal_v2_source.zip` | 25,232 | `0027fe02bd123c04cef8b25a0a56b88bf408660420d7c3dcc3de69e31a73185a` |
| `part_d_even_orthogonal_symplectic_spin_v2_frozen.pdf` | 609,406 | `f0a801caf1dc969477af281583efbf6a3655c5213eae63e159ad74619e6a9041` |
| `part_d_even_orthogonal_symplectic_spin_v2_source.zip` | 39,719 | `716226f0b7b60e7e9fa3c019360724df263ce53147c97f37f60c03279beee58b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `bb10f376d675a9d34b7793c100c436eaebcbae28f18f4c48e1462a0cbb97aa05`) at **`2026-12-23 17:32:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `part_a_ranks_three_to_six_v2_frozen.pdf.tsr` certifies `part_a_ranks_three_to_six_v2_frozen.pdf` (SHA-256 `abfe0d901f39dc55065d7f4673cf37dbbbeb3d688839ab4556135e1363b5afee`) at **`2026-12-23 17:32:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `bb10f376d675a9d34b7793c100c436eaebcbae28f18f4c48e1462a0cbb97aa05`) — **Pending Bitcoin confirmation — submitted 2026-12-23 17:32 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `part_a_ranks_three_to_six_v2_frozen.pdf.ots` certifies `part_a_ranks_three_to_six_v2_frozen.pdf` (SHA-256 `abfe0d901f39dc55065d7f4673cf37dbbbeb3d688839ab4556135e1363b5afee`) — **Pending Bitcoin confirmation — submitted 2026-12-23 17:32 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25574978
- **GitHub:** https://github.com/david44hello/paper_classical-spin-big-image/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25574978`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_classical-spin-big-image/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_classical-spin-big-image`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_classical-spin-big-image (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `part_a_ranks_three_to_six_v2_frozen.pdf` and `part_a_ranks_three_to_six_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```

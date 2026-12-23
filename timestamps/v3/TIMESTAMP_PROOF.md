# Cryptographic Timestamp Proof — paper_papadimitriou-yannakakis-1982-exact-matching (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_papadimitriou-yannakakis-1982-exact-matching (v3)`
- **Proof Package Generated:** `2026-12-23 17:02:36 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a05a49ade1bd2ec537324cf5967e2a717e721a757166482297217a7bab222e6d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 17:02:34 UTC** (signed by DigiCert, serial `0x6235CC1BB26352D0AD0DE4BEE559C566`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 17:02 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Deterministic_Exact_Matching_in_Subexponential_Time_v3_frozen.pdf` | 708,295 | `c4fd5acf7b15808fb6217d7503183d5e11bfb00acba3627e424a9bcf5a836196` |
| `Goel_Deterministic_Exact_Matching_in_Subexponential_Time_v3_source.zip` | 21,553 | `1478ca2c298ab6081097001279bc33f7e05bc2629fd2fb6fa96c36fe16396bbf` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a05a49ade1bd2ec537324cf5967e2a717e721a757166482297217a7bab222e6d`) at **`2026-12-23 17:02:34 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Deterministic_Exact_Matching_in_Subexponential_Time_v3_frozen.pdf.tsr` certifies `Goel_Deterministic_Exact_Matching_in_Subexponential_Time_v3_frozen.pdf` (SHA-256 `c4fd5acf7b15808fb6217d7503183d5e11bfb00acba3627e424a9bcf5a836196`) at **`2026-12-23 17:02:34 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a05a49ade1bd2ec537324cf5967e2a717e721a757166482297217a7bab222e6d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 17:02 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Deterministic_Exact_Matching_in_Subexponential_Time_v3_frozen.pdf.ots` certifies `Goel_Deterministic_Exact_Matching_in_Subexponential_Time_v3_frozen.pdf` (SHA-256 `c4fd5acf7b15808fb6217d7503183d5e11bfb00acba3627e424a9bcf5a836196`) — **Pending Bitcoin confirmation — submitted 2026-12-23 17:02 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25573903
- **GitHub:** https://github.com/david44hello/paper_papadimitriou-yannakakis-1982-exact-matching/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25573903`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_papadimitriou-yannakakis-1982-exact-matching/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_papadimitriou-yannakakis-1982-exact-matching`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Deterministic_Exact_Matching_in_Subexponential_Time_v3_frozen.pdf` and `Goel_Deterministic_Exact_Matching_in_Subexponential_Time_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```

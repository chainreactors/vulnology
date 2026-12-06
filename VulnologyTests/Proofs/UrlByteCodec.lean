import Vulnology.CWE.UrlByteCodec

namespace VulnologyTests.Proofs.UrlByteCodec

theorem url_byte_codec_uri_plus_literal : (
open CWE.UrlByteCodec in decode .uriComponent [43] = .ok [43]
) :=
open CWE.UrlByteCodec in uri_plus_is_literal

theorem url_byte_codec_form_plus_space : (
open CWE.UrlByteCodec in decode .formComponent [43] = .ok [32]
) :=
open CWE.UrlByteCodec in form_plus_is_space

theorem url_byte_codec_escaped_plus_not_rescanned : (
open CWE.UrlByteCodec in decode .formComponent [37,50,66] = .ok [43]
) :=
open CWE.UrlByteCodec in form_escaped_plus_is_plus

theorem url_byte_codec_both_hex_cases : (
open CWE.UrlByteCodec in decode .uriComponent [37,50,102,37,50,70] = .ok [47,47]
) :=
open CWE.UrlByteCodec in both_hex_cases

theorem url_byte_codec_mixed_literal_encoding : (
open CWE.UrlByteCodec in decode .uriComponent [97,37,54,50,99] = .ok [97,98,99]
) :=
open CWE.UrlByteCodec in mixed_literal_and_encoding

theorem url_byte_codec_one_pass : (
open CWE.UrlByteCodec in decode .uriComponent [37,50,53,54,49] = .ok [37,54,49]
) :=
open CWE.UrlByteCodec in percent_is_not_recursively_rescanned

theorem url_byte_codec_high_byte : (
open CWE.UrlByteCodec in decode .uriComponent [37,70,70] = .ok [255]
) :=
open CWE.UrlByteCodec in encoded_high_byte_is_not_utf8_interpretation

theorem url_byte_codec_truncated : (
open CWE.UrlByteCodec in decode .uriComponent [37,50] = .error (.truncatedEscape 0)
) :=
open CWE.UrlByteCodec in truncated_escape_is_explicit

theorem url_byte_codec_invalid_raw_byte : (
open CWE.UrlByteCodec in decode .uriComponent [256] = .error (.invalidByte 0)
) :=
open CWE.UrlByteCodec in invalid_raw_byte_is_explicit

theorem url_byte_codec_invalid_escape_byte : (
open CWE.UrlByteCodec in decode .uriComponent [37,256,48] = .error (.invalidByte 1)
) :=
open CWE.UrlByteCodec in invalid_escape_byte_is_explicit

theorem url_byte_codec_sound : (
open CWE.UrlByteCodec in ∀ dialect input output, decode dialect input = .ok output → Decodes dialect input output
) :=
open CWE.UrlByteCodec in @decode_sound

theorem url_byte_codec_output_bounded : (
open CWE.UrlByteCodec in ∀ dialect input output, Decodes dialect input output → ∀ byte ∈ output, byte < 256
) :=
open CWE.UrlByteCodec in @decoded_output_is_bytes

end VulnologyTests.Proofs.UrlByteCodec

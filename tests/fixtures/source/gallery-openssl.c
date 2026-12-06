#include <openssl/ssl.h>
#include <stdio.h>
#include <string.h>

static int admits_peer(int complete, int peer_present, int verifies_peer, int result_ok) {
    return complete && peer_present && verifies_peer && result_ok;
}

/* Observe a fresh client object without attaching a transport. */
int main(void) {
    SSL_CTX *ctx = SSL_CTX_new(TLS_client_method());
    if (ctx == NULL) return 1;
    SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL);
    SSL *ssl = SSL_new(ctx);
    int status = 1;
    if (ssl == NULL || SSL_set1_host(ssl, "gallery.example") != 1) goto done;

    const X509 *peer = SSL_get0_peer_certificate(ssl);
    int complete = SSL_is_init_finished(ssl);
    int verifies_peer = (SSL_get_verify_mode(ssl) & SSL_VERIFY_PEER) != 0;
    int result_ok = SSL_get_verify_result(ssl) == X509_V_OK;
    int admitted = admits_peer(complete, peer != NULL, verifies_peer, result_ok);
    const char *host = X509_VERIFY_PARAM_get0_host(SSL_get0_param(ssl), 0);
    if (host == NULL || strcmp(host, "gallery.example") != 0) goto done;

    /* Replay every Boolean input to the same decision function. */
    unsigned mask = 0;
    for (unsigned i = 0; i < 16; ++i) {
        if (admits_peer(i & 8, i & 4, i & 2, i & 1)) mask |= 1u << i;
    }
    printf("{\"version\":\"%s\",\"contextInherited\":%s,\"host\":\"%s\","
           "\"complete\":%s,\"peerPresent\":%s,\"verifiesPeer\":%s,"
           "\"resultOK\":%s,\"admitted\":%s,\"gateMask\":%u}\n",
           OpenSSL_version(OPENSSL_VERSION), SSL_get_SSL_CTX(ssl) == ctx ? "true" : "false", host,
           complete ? "true" : "false", peer != NULL ? "true" : "false", verifies_peer ? "true" : "false",
           result_ok ? "true" : "false", admitted ? "true" : "false", mask);
    status = 0;
done:
    SSL_free(ssl);
    SSL_CTX_free(ctx);
    return status;
}

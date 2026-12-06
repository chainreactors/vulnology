import java.io.IOException;
import java.net.ServerSocket;
import java.net.Socket;
import java.net.SocketAddress;

interface ChannelService {
    void openPeer(SocketAddress peer) throws IOException;
    void awaitPeer() throws IOException;
}

final class EnterpriseChannel {
    void select(int path, Socket client, SocketAddress peer, ServerSocket server, ChannelService service) throws IOException {
        switch (path) {
            case 0 -> client.connect(peer);
            case 1 -> server.accept();
            case 2 -> service.openPeer(peer);
            case 3 -> service.awaitPeer();
        }
    }
}
